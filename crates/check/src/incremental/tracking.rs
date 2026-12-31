//! Collect inputs while checking. A retry keeps earlier reads, and an
//! open projection contributes its inputs to each result that uses it.

use ids::{ConstArguments, DeclarationCopy};
use model::semantic_types::{CheckedConstant, ConstArgument, Constant, Type, TypeId, Types};
use model::thir::Symbol;
use resolve::Lookup;
use rustc_hash::{FxHashMap, FxHashSet};

use super::{Dependencies, Read, Snapshot, Tracking, fingerprint};
use crate::core::results::declaration_result;
use crate::{Checker, Checking, Tables};

impl From<Checking> for Read {
    fn from(result: Checking) -> Self {
        Read::Result(result)
    }
}

impl From<Lookup<'_>> for Read {
    fn from(lookup: Lookup<'_>) -> Self {
        match lookup {
            Lookup::Name(
                scope,
                _,
                Some(Symbol::Function(id) | Symbol::Type(id) | Symbol::Constant(id)),
            ) => Read::Found(scope, id),
            Lookup::Name(scope, name, _) => Read::Name(scope, name.into()),
            Lookup::Names(scope) => Read::Names(scope),
        }
    }
}

impl Dependencies {
    fn read_type(&mut self, types: &Types, by: Checking, root: TypeId) {
        let Some(reads) = self.reads.get_mut(&by) else {
            return;
        };
        let mut pending = Vec::new();
        let mut next = Some(root);
        while let Some(ty) = next {
            if self.read_types.insert((by, ty)) {
                // Returning `&I` depends on I for the next edit. Only using
                // its methods depends on their pending constraints now.
                if let Some(copy) = types.written_declaration(ty) {
                    reads.insert(Read::Result(declaration_result(types, copy)));
                }
                pending.extend(types.reached(ty));
            }
            next = pending.pop();
        }
    }
}

impl Tracking {
    pub fn new(modules: usize) -> Self {
        Self {
            modules: (0..modules).map(|_| Dependencies::default()).collect(),
            projections: FxHashMap::default(),
            resumed: FxHashSet::default(),
        }
    }

    pub fn snapshots(self) -> impl Iterator<Item = Snapshot> {
        self.modules.into_iter().map(|module| module.snapshot)
    }

    /// Never restore over work already started. Reads survive retries,
    /// so a record alone cannot tell us whether the result is ready.
    pub(super) fn has_record(&self, tables: &Tables, result: Checking) -> bool {
        let Some(module) = tables.instance_module(result.copy()) else {
            return false;
        };
        let tracking = &self.modules[module.index()];
        tracking.snapshot.results.contains_key(&result) || tracking.reads.contains_key(&result)
    }

    /// Whether this compile restored the body with all its dependencies.
    pub fn reused_body(&self, tables: &Tables, copy: DeclarationCopy) -> bool {
        let Some(module) = tables.instance_module(copy) else {
            return false;
        };
        self.modules
            .get(module.index())
            .and_then(|tracking| tracking.snapshot.results.get(&Checking::Body(copy)))
            .is_some_and(|kept| kept.reused)
    }

    fn reads_for(&mut self, tables: &Tables, by: Checking) -> Option<&mut FxHashSet<Read>> {
        self.modules[tables.result_module(by).index()]
            .reads
            .get_mut(&by)
    }

    /// A resumed copy can run again but still carry an error from its
    /// earlier caller. Keep it out of the next compile's reusable results.
    pub(crate) fn on_resume(mut tracking: Option<&mut Self>) -> impl FnMut(DeclarationCopy) + '_ {
        move |copy| {
            if let Some(tracking) = &mut tracking {
                tracking.resumed.insert(copy);
            }
        }
    }

    /// An interrupted copy may have changed roots. Its first error still
    /// belongs to the earlier expansion.
    pub(super) fn interrupted(&self, tables: &Tables, copy: DeclarationCopy) -> bool {
        tables.blocked_by_limit(copy) || self.resumed.contains(&copy)
    }

    /// A compile-time run depends on each concrete body it reached.
    pub fn record_run_bodies(
        &mut self,
        tables: &Tables,
        by: Checking,
        functions: impl IntoIterator<Item = DeclarationCopy>,
    ) {
        if let Some(reads) = self.reads_for(tables, by) {
            reads.extend(
                functions
                    .into_iter()
                    .map(|copy| Read::Result(Checking::Body(copy))),
            );
        }
    }
}

impl Checker<'_, '_> {
    /// A retry depends on what invalidated the first result. A concrete
    /// declaration also depends on the arguments that made its copy.
    pub(crate) fn begin_reads(&mut self, result: Checking) {
        let Some(tracking) = self.services.tracking() else {
            return;
        };
        let module = self.tables.result_module(result).index();
        let inputs = &mut tracking.modules[module];
        inputs.reads.entry(result).or_default();
        let Checking::Declaration(copy) = result else {
            return;
        };
        if copy.arguments == ConstArguments::NONE || !self.tables.copies.contains_key(&copy) {
            return;
        }
        let types = &self.tables.types;
        for argument in types.arguments(copy.arguments) {
            let ty = match argument {
                ConstArgument::Type(ty)
                | ConstArgument::Value(CheckedConstant::PerCopy(ty))
                | ConstArgument::Value(CheckedConstant::Known(Constant { ty, .. })) => *ty,
            };
            inputs.read_type(types, result, ty);
        }
    }

    /// A distinct type has a definition even before its arguments are known.
    /// Its declaration is saved under the bare name, which cannot restore it.
    pub(crate) fn record_open_parts(
        &mut self,
        named: TypeId,
        parts: impl ExactSizeIterator<Item = Option<TypeId>>,
    ) {
        let frame = *self.frame();
        let Some(tracking) = self.services.tracking() else {
            return;
        };
        let definition = frame.source.definition;
        let inputs = &mut tracking.modules[definition.module.index()];
        let base = self.tables.types.written(named).underlying();
        if base.is_some() {
            inputs
                .reads
                .get_mut(&frame.result)
                .expect("an open check records its reads")
                .insert(Read::Projection(frame.source));
        }
        // A use such as Box<i32, U> must not replace the declaration's Box<T, U>.
        if !frame.is_generic_declaration() {
            return;
        }
        let fingerprint = fingerprint::open_parts(self.modules, &self.tables.types, base, parts);
        inputs
            .snapshot
            .open_part_fingerprints
            .insert(definition.index, fingerprint);
    }

    /// An open type has no snapshot of its own. Move its inputs out of
    /// the active check once and include them in every caller's snapshot.
    pub(crate) fn read_projection(&mut self, given: DeclarationCopy, fresh: bool) {
        let Some(tracking) = self.services.tracking() else {
            return;
        };
        if fresh {
            let result = Checking::Declaration(given);
            let module = self.tables.result_module(result).index();
            let reads = tracking.modules[module]
                .reads
                .remove(&result)
                .expect("an open check records its reads");
            if reads.is_empty() {
                return;
            }
            tracking.projections.insert(given, reads);
        }
        if let Some(inputs) = tracking.projections.get(&given)
            && let Some(by) = self.tables.building()
        {
            tracking.modules[self.tables.result_module(by).index()]
                .reads
                .get_mut(&by)
                .expect("a result records its reads")
                .extend(inputs.iter().cloned());
        }
    }

    /// A name is allocated only if a result will retain it.
    pub(crate) fn track_read(&mut self, read: impl Into<Read>) {
        if let Some(by) = self.tables.building()
            && let Some(tracking) = self.services.tracking()
            && let Some(reads) = tracking.reads_for(self.tables, by)
        {
            reads.insert(read.into());
        }
    }

    /// Struct and enum fingerprints already include their parts and layout.
    /// A signature also depends on the types it names.
    pub(crate) fn track_copy_type(&mut self, ty: TypeId) {
        if !matches!(
            self.tables.types[ty],
            Type::Struct { .. } | Type::Enum { .. }
        ) {
            self.read_types(Some(ty));
        }
    }

    /// A nested type can change without changing the enclosing layout.
    pub(crate) fn read_types(&mut self, ty: Option<TypeId>) {
        if let (Some(by), Some(ty)) = (self.tables.building(), ty)
            && let Some(tracking) = self.services.tracking()
        {
            let module = self.tables.result_module(by).index();
            tracking.modules[module].read_type(&self.tables.types, by, ty);
        }
    }
}
