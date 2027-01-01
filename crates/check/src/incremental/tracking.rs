//! Collect inputs while checking. A retry keeps earlier reads, and an
//! open projection contributes its inputs to each result that uses it.

use ids::{ConstArguments, DeclarationCopy};
use model::program::Module;
use model::semantic_types::{CheckedConstant, ConstArgument, Constant, Type, TypeId, Types};
use model::thir::Symbol;
use resolve::Lookup;
use rustc_hash::{FxHashMap, FxHashSet};

use super::{Dependencies, Read, Snapshot, Tracking, fingerprint};
use crate::core::results::declaration_result;
use crate::dependencies;
use crate::{Checking, Tables};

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

    fn current_reads(&mut self, tables: &Tables) -> Option<&mut FxHashSet<Read>> {
        self.reads_for(tables, tables.building()?)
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

impl dependencies::Sink for Tracking {
    /// A retry depends on what invalidated the first result. A concrete
    /// declaration also depends on the arguments that made its copy.
    fn begin(&mut self, tables: &Tables, result: Checking) {
        let module = tables.result_module(result).index();
        let inputs = &mut self.modules[module];
        inputs.reads.entry(result).or_default();
        let Checking::Declaration(copy) = result else {
            return;
        };
        if copy.arguments == ConstArguments::NONE || tables.instance_module(copy).is_none() {
            return;
        }
        let types = &tables.types;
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
    fn open_parts(
        &mut self,
        tables: &Tables,
        modules: &[Module],
        source: DeclarationCopy,
        named: TypeId,
        generic_declaration: bool,
        parts: &mut dyn ExactSizeIterator<Item = Option<TypeId>>,
    ) {
        let definition = source.definition;
        let inputs = &mut self.modules[definition.module.index()];
        let base = tables.types.written(named).underlying();
        if base.is_some() {
            let by = tables.building().expect("checking an open type");
            inputs
                .reads
                .get_mut(&by)
                .expect("an open check records its reads")
                .insert(Read::Projection(source));
        }
        if generic_declaration {
            let fingerprint = fingerprint::open_parts(modules, &tables.types, base, parts);
            inputs
                .snapshot
                .open_part_fingerprints
                .insert(definition.index, fingerprint);
        }
    }

    /// An open type has no snapshot of its own. Move its inputs out of
    /// the active check once and include them in every caller's snapshot.
    fn projection(&mut self, tables: &Tables, given: DeclarationCopy, fresh: bool) {
        if fresh {
            let result = Checking::Declaration(given);
            let module = tables.result_module(result).index();
            let reads = self.modules[module]
                .reads
                .remove(&result)
                .expect("an open check records its reads");
            if reads.is_empty() {
                return;
            }
            self.projections.insert(given, reads);
        }
        if let Some(inputs) = self.projections.get(&given)
            && let Some(by) = tables.building()
        {
            self.modules[tables.result_module(by).index()]
                .reads
                .get_mut(&by)
                .expect("a result records its reads")
                .extend(inputs.iter().cloned());
        }
    }

    /// A name is allocated only if a result will retain it.
    fn lookup(&mut self, tables: &Tables, lookup: Lookup<'_>) {
        let Some(reads) = self.current_reads(tables) else {
            return;
        };
        reads.insert(match lookup {
            Lookup::Name(
                scope,
                _,
                Some(Symbol::Function(id) | Symbol::Type(id) | Symbol::Constant(id)),
            ) => Read::Found(scope, id),
            Lookup::Name(scope, name, _) => Read::Name(scope, name.into()),
            Lookup::Names(scope) => Read::Names(scope),
        });
    }

    fn result(&mut self, tables: &Tables, used: Checking) {
        if let Some(reads) = self.current_reads(tables) {
            reads.insert(Read::Result(used));
        }
    }

    /// A resumed copy can still carry an error from its earlier caller.
    fn resumed(&mut self, copy: DeclarationCopy) {
        self.resumed.insert(copy);
    }

    /// Struct and enum fingerprints already include their parts and layout.
    fn copy_type(&mut self, tables: &Tables, ty: TypeId) {
        if !matches!(tables.types[ty], Type::Struct { .. } | Type::Enum { .. }) {
            self.selected_type(tables, ty);
        }
    }

    /// A nested type can change without changing the enclosing layout.
    fn selected_type(&mut self, tables: &Tables, ty: TypeId) {
        if let Some(by) = tables.building() {
            let module = tables.result_module(by).index();
            self.modules[module].read_type(&tables.types, by, ty);
        }
    }
}
