//! What each result reads (`Read`), its fingerprints, and how a compile
//! settles the results a compile before kept: each group of results that
//! read each other is reused while its texts and the reads leaving it are
//! as they were, else checked again (docs/reuse-per-declaration.md, 3.2).

use std::hash::{DefaultHasher, Hash, Hasher};
use std::path::{Path, PathBuf};
use std::sync::Arc;

use arena::Id;
use diagnostics::Diagnostic;
use ids::{ConstArguments, DeclarationCopy, DefId, ModuleId};
use model::program::{Import, Module};
use model::semantic_types::{CheckedConstant, ConstArgument, Constant, Type, TypeId, Types};
use model::thir::Symbol;
use rustc_hash::{FxHashMap, FxHashSet};
use source::{Origin, Owner, Span};
use tree::ast;

use crate::results::Declaration;
use crate::scope;
use crate::{Checker, Checking, ModuleChecks, Tables};

/// Reads collected until the module finishes and can fingerprint each result.
#[derive(Default)]
pub(super) struct Dependencies {
    pub(super) snapshot: Snapshot,
    reads: FxHashMap<Checking, FxHashSet<Read>>,
    /// Each result walks a type's reachable declarations only once.
    read_types: FxHashSet<(Checking, TypeId)>,
}

/// Inputs needed to validate one module on the next edit. Pending
/// reads belong to this compile and never enter the snapshot.
#[derive(Default)]
pub struct Snapshot {
    resolution: Option<ModuleResolution>,
    results: FxHashMap<Checking, Kept>,
    /// Checked fields or payloads without a layout, in declaration order.
    open_parts: FxHashMap<u32, Arc<[Option<TypeId>]>>,
}

/// What one result read, kept between compiles.
struct Kept {
    /// Its source and the signatures containing its other source positions.
    text: u64,
    /// Start of each declaration containing a diagnostic, generic use or
    /// editor fact. Reuse shifts those positions when a declaration moves.
    places: Vec<(DefId, u32)>,
    /// Bodies need their own reuse check. Failed copies cannot be reused.
    /// Only comparable reads have a fingerprint.
    reads: Box<[(Read, Option<u64>)]>,
    /// Taken from a compile before, not checked in this one.
    reused: bool,
}

/// Stable identities of a module and the files its imports resolved to.
struct ModuleResolution {
    path: String,
    imports: Box<[PathBuf]>,
}

/// What a result reads, by a key that outlives a compile.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Read {
    /// A declaration's type, signature or value, or a body needed at compile time.
    Result(Checking),
    /// A distinct target such as `Number<T>` has no saved result of its own.
    /// Its reader inherits the inputs and restores the target when they hold.
    Projection(DeclarationCopy),
    /// That a name of the owner in a module stands for the declaration it
    /// found: the declaration's own name, looked up there now, finds it.
    Found(ModuleId, scope::Owner, DefId),
    /// What a name of the owner stands for in a module, here not a
    /// declaration: nothing, or an import (`utils` of the module).
    Name(ModuleId, scope::Owner, Box<str>),
    /// Every name of the owner in a module.
    Names(ModuleId, scope::Owner),
}

pub(super) struct OpenParts {
    parts: Box<[Option<TypeId>]>,
    reads: FxHashSet<Read>,
}

fn resolved_imports(modules: &[Module], module: ModuleId) -> impl Iterator<Item = &Path> {
    modules[module.index()]
        .imports
        .iter()
        .map(|import| modules[import.module.index()].ast.file.disk_path())
}

/// The signature check needs to know whether a body exists. Include its
/// opening brace, but leave the contents to the body's own check.
fn signature_text(tree: &ast::Tree, declaration: Id<ast::Decl>) -> Option<&str> {
    let ast::Decl::Function(function) = &tree.decls[declaration] else {
        return None;
    };
    let mut span = tree.decls.span(declaration);
    if let Some(body) = function.body {
        span.end = tree.blocks.span(body).start + 1;
    }
    Some(tree.file.slice(span))
}

impl Snapshot {
    /// The same source can resolve imports differently after a project edit.
    /// Even another module's saved copies may depend on those imports.
    pub fn resolution_changed(
        &self,
        checks: &ModuleChecks,
        modules: &[Module],
        module: ModuleId,
    ) -> bool {
        let resolution = self
            .resolution
            .as_ref()
            .expect("a cached check is finished");
        let new = &modules[module.index()];
        resolution.path != new.path
            || (resolution
                .imports
                .iter()
                .map(PathBuf::as_path)
                .ne(resolved_imports(modules, module))
                && (Arc::ptr_eq(&checks.file, &new.ast.file)
                    || checks.file.text == new.ast.file.text))
    }

    /// Which results the checker took from an earlier compile.
    pub fn reuse_status(&self) -> impl Iterator<Item = (DefId, bool)> + '_ {
        self.results
            .iter()
            .map(|(result, kept)| (result.definition(), kept.reused))
    }

    /// Each saved result and the declarations and bodies it read.
    /// Name lookups only need the current program.
    pub fn kept_results(
        &self,
    ) -> impl Iterator<Item = (Checking, impl Iterator<Item = Checking> + '_)> {
        self.results.iter().map(|(&result, kept)| {
            let reads = kept.reads.iter().filter_map(|(read, _)| match *read {
                Read::Result(result) => Some(result),
                Read::Projection(_) | Read::Found(..) | Read::Name(..) | Read::Names(..) => None,
            });
            (result, reads)
        })
    }
}

/// Both current and future reads of an open generic depend on its declaration.
fn declaration_result(types: &Types, mut copy: DeclarationCopy) -> Checking {
    if types.arguments_open(copy.arguments) {
        copy.arguments = ConstArguments::NONE;
    }
    Checking::Declaration(copy)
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

impl Tables {
    /// Enable dependency collection before checking the first module.
    pub fn track_dependencies(&mut self) {
        self.dependencies = self
            .module_checks
            .iter()
            .map(|_| Dependencies::default())
            .collect();
    }

    /// Whether the compile keeps dependencies for the next edit.
    pub fn records_reads(&self) -> bool {
        !self.dependencies.is_empty()
    }

    /// The declaration already resolved these types. Keep them for readers
    /// of its face without giving the bare name a layout or type arguments.
    pub(crate) fn keep_open_parts(&mut self, parts: impl Iterator<Item = Option<TypeId>>) {
        if !self.records_reads() {
            return;
        }
        let by = self.building().expect("checking a type declaration");
        let module = self.result_module(by).index();
        self.dependencies[module]
            .snapshot
            .open_parts
            .insert(by.definition().index, parts.collect());
    }

    /// A projection is shared only in this compile. Take its reads out
    /// of the results that would otherwise survive to the next one.
    pub(crate) fn finish_open_parts(
        &mut self,
        given: DeclarationCopy,
        parts: Box<[Option<TypeId>]>,
    ) {
        let reads = if self.records_reads() {
            let result = Checking::Declaration(given);
            let module = self.result_module(result).index();
            let mut reads = self.dependencies[module]
                .reads
                .remove(&result)
                .expect("an open check records its reads");
            if self.types.has_definition(given) {
                reads.insert(Read::Projection(given));
            }
            reads
        } else {
            FxHashSet::default()
        };
        self.open_part_types
            .insert(given, OpenParts { parts, reads });
    }

    /// Each user already reads the declaration. Inherit what resolving the
    /// parts with these arguments read, even when another user checked them.
    pub(crate) fn read_open_parts(&mut self, given: DeclarationCopy) -> &[Option<TypeId>] {
        let checked = &self.open_part_types[&given];
        if !checked.reads.is_empty()
            && let Some(by) = self.building()
        {
            let module = self.result_module(by).index();
            let reads = self.dependencies[module]
                .reads
                .get_mut(&by)
                .expect("a result records its reads");
            reads.extend(checked.reads.iter().cloned());
        }
        &checked.parts
    }

    /// A fresh result records its own reads until the module finishes.
    pub(crate) fn begin_reads(&mut self, result: Checking) {
        if self.records_reads() {
            let module = self.result_module(result).index();
            // A retry must still depend on what invalidated the first result.
            self.dependencies[module].reads.entry(result).or_default();
        }
    }

    /// A concrete copy can be reused independently of its caller. It depends
    /// on the types it was given, including the types of constant values.
    pub(crate) fn read_copy_arguments(&mut self, copy: DeclarationCopy, kept_in: ModuleId) {
        if !self.records_reads() {
            return;
        }
        let dependencies = &mut self.dependencies[kept_in.index()];
        for argument in self.types.arguments(copy.arguments) {
            let ty = match argument {
                ConstArgument::Type(ty)
                | ConstArgument::Value(CheckedConstant::PerCopy(ty))
                | ConstArgument::Value(CheckedConstant::Known(Constant { ty, .. })) => *ty,
            };
            dependencies.read_type(&self.types, Checking::Declaration(copy), ty);
        }
    }

    /// Never restore over work already started. Reads survive retries,
    /// so a record alone cannot tell us whether the result is ready.
    fn has_record(&self, result: Checking) -> bool {
        let Some(module) = self.instance_module(result.copy()) else {
            return false;
        };
        let tracking = &self.dependencies[module.index()];
        tracking.snapshot.results.contains_key(&result) || tracking.reads.contains_key(&result)
    }

    /// Whether this compile restored the body with all its dependencies.
    pub fn reused_body(&self, copy: DeclarationCopy) -> bool {
        let Some(module) = self.instance_module(copy) else {
            return false;
        };
        self.dependencies
            .get(module.index())
            .and_then(|tracking| tracking.snapshot.results.get(&Checking::Body(copy)))
            .is_some_and(|kept| kept.reused)
    }

    /// Records that the result being built read `read`. Only a result
    /// reads: a check settling kept results is not kept itself.
    fn read(&mut self, read: Read) {
        if let Some(by) = self.building()
            && let Some(reads) = self.reads_for(by)
        {
            reads.insert(read);
        }
    }

    fn reads_for(&mut self, by: Checking) -> Option<&mut FxHashSet<Read>> {
        if !self.records_reads() {
            return None;
        }
        let module = self.result_module(by).index();
        self.dependencies[module].reads.get_mut(&by)
    }

    pub fn read_result(&mut self, used: Checking) {
        let pending = !self.pending_readers.is_empty();
        if !pending && !self.records_reads() {
            return;
        }
        let Some(by) = self.building() else {
            return;
        };
        if pending {
            self.read_pending(by, |input| input == used);
        }
        if matches!(used, Checking::Declaration(_))
            && let Some(reads) = self.reads_for(by)
        {
            reads.insert(Read::Result(used));
        }
    }

    /// A compile-time run depends on each concrete body it reached.
    pub fn record_run_bodies(
        &mut self,
        by: Checking,
        functions: impl IntoIterator<Item = DeclarationCopy>,
    ) {
        if let Some(reads) = self.reads_for(by) {
            reads.extend(
                functions
                    .into_iter()
                    .map(|copy| Read::Result(Checking::Body(copy))),
            );
        }
    }
}

impl<'p> Checker<'_, 'p> {
    /// A struct or enum already includes its parts and layout in its face.
    /// Signatures also depend on the layout of the types they name.
    pub(crate) fn read_copy_type(&mut self, copy: DeclarationCopy, ty: TypeId) {
        self.tables.read_result(Checking::Declaration(copy));
        if !matches!(
            self.tables.types[ty],
            Type::Struct { .. } | Type::Enum { .. }
        ) {
            self.read_types(Some(ty));
        }
    }

    /// Records that the result being built read the declaration of each
    /// declared type that `ty` reaches: in its parts, its fields and its
    /// signatures, through pointers too. A change to any of them checks the
    /// result again.
    pub(crate) fn read_types(&mut self, ty: Option<TypeId>) {
        if !self.tables.records_reads() {
            return;
        }
        let (Some(by), Some(ty)) = (self.tables.building(), ty) else {
            return;
        };
        let module = self.tables.result_module(by).index();
        self.tables.dependencies[module].read_type(&self.tables.types, by, ty);
    }

    pub(crate) fn read_declaration(&mut self, copy: DeclarationCopy) {
        self.tables
            .read_result(declaration_result(&self.tables.types, copy));
    }

    /// Keep a declaration by its stable slot. Other lookups, including
    /// misses, need the spelling so an edit can change the answer.
    pub(crate) fn name_in(
        &mut self,
        module: ModuleId,
        owner: scope::Owner,
        name: &str,
    ) -> Option<Symbol> {
        let found = scope::name_of(self.modules, module, owner, name);
        if !self.tables.records_reads() {
            return found;
        }
        let read = match found {
            Some(Symbol::Function(id) | Symbol::Type(id) | Symbol::Constant(id)) => {
                Read::Found(module, owner, id)
            }
            _ => Read::Name(module, owner, name.into()),
        };
        self.tables.read(read);
        found
    }

    /// Suggestions depend on the whole set of visible names.
    pub(crate) fn names_in(
        &mut self,
        module: ModuleId,
        owner: scope::Owner,
    ) -> impl Iterator<Item = (&'p str, Symbol)> + use<'p> {
        self.tables.read(Read::Names(module, owner));
        scope::names_of(self.modules, module, owner)
    }

    /// A new alias can change a suggestion even if the old name still resolves.
    pub(crate) fn import_names(
        &mut self,
        target: ModuleId,
    ) -> impl Iterator<Item = &'p str> + Clone + use<'p> {
        self.tables
            .read(Read::Names(self.current_module(), scope::Owner::Module));
        self.module()
            .imports
            .iter()
            .filter(move |import| import.module == target)
            .filter_map(Import::name)
    }

    /// Finishes the check of `module`: each result it built keeps its reads
    /// with their fingerprints, everything read being settled now.
    pub fn finish_module(&mut self, module: ModuleId) {
        if !self.tables.records_reads() {
            return;
        }
        self.tables.release_previous_facts(module);
        let reads = std::mem::take(&mut self.tables.dependencies[module.index()].reads);
        for (result, keys) in reads {
            // Keep interrupted checks settled for later importers in this
            // compile. Their signatures and bodies cannot be reused apart.
            if self.tables.affected_by_limit(result.copy()) {
                self.tables.dependencies[module.index()]
                    .reads
                    .insert(result, keys);
                continue;
            }
            let places = self.found_places(module, result);
            let text = self
                .text_fingerprint(result, &places)
                .expect("fresh source positions have declarations");
            let reads = (keys.into_iter())
                .map(|read| {
                    let fingerprint = self.fingerprint(&read);
                    (read, fingerprint)
                })
                .collect();
            let kept = Kept {
                text,
                places,
                reads,
                reused: false,
            };
            self.tables.dependencies[module.index()]
                .snapshot
                .results
                .insert(result, kept);
        }
        self.tables.dependencies[module.index()].snapshot.resolution = Some(ModuleResolution {
            path: self.modules[module.index()].path.clone(),
            imports: resolved_imports(self.modules, module)
                .map(Path::to_owned)
                .collect(),
        });
    }

    /// Validate a whole group without starting new checks out of source order.
    pub fn group_holds(
        &self,
        previous: &ModuleChecks,
        snapshot: &Snapshot,
        group: &FxHashSet<Checking>,
    ) -> bool {
        for &member in group {
            let kept = &snapshot.results[&member];
            let cycle = previous
                .diagnostics
                .for_check(member)
                .any(|diagnostic| diagnostic.code == diagnostics::CIRCULAR_DEPENDENCY);
            // A copy with an error is made again: what its use reports, as a
            // false `where`, is worked out anew (`use_copy`).
            let failed_copy = previous
                .copies
                .get(&member.copy())
                .is_some_and(|&ty| self.tables.copy_failed(ty));
            if self.tables.has_record(member)
                || self.text_fingerprint(member, &kept.places) != Some(kept.text)
                || cycle
                || failed_copy
            {
                return false;
            }
        }
        for &member in group {
            for (read, fingerprint) in &snapshot.results[&member].reads {
                if matches!(read, Read::Projection(_)) {
                    continue; // Its inputs are checked in this same list.
                }
                if let Read::Result(Checking::Body(copy)) = *read {
                    if !self.tables.reused_body(copy) {
                        return false;
                    }
                    continue;
                }
                if let Read::Result(result @ Checking::Declaration(copy)) = *read {
                    if group.contains(&result) {
                        continue;
                    }
                    // A caller must request an interrupted body again.
                    if self.tables.affected_by_limit(copy) {
                        return false;
                    }
                }
                if fingerprint.is_none() || self.fingerprint(read) != *fingerprint {
                    return false;
                }
            }
        }
        true
    }

    /// Takes `result` from `previous` whole: its type or constant, what it
    /// found, each place moved as its declaration moved since, and what it
    /// read. Only a fresh check finds a place anew.
    pub fn reuse_result(&mut self, previous: &ModuleChecks, snapshot: &Snapshot, result: Checking) {
        // A kept copy joins this compile's table, kept by the module whose
        // results are settled, before anything asks for its module.
        if let Checking::Declaration(copy) = result {
            self.tables.types.reuse_definition(copy);
            if copy.arguments != ConstArguments::NONE {
                let compiling = self.tables.compiling;
                self.tables.reuse_copy(copy, compiling);
            }
        }
        let kept = &snapshot.results[&result];
        let shifts: Vec<(DefId, i64)> = (kept.places.iter())
            .map(|&(definition, then)| {
                let now = self.declaration_start(definition);
                (definition, i64::from(now) - i64::from(then))
            })
            .collect();
        let places = (kept.places.iter())
            .map(|&(definition, _)| (definition, self.declaration_start(definition)))
            .collect();
        let reads = kept.reads.iter().map(|entry| {
            if let (Read::Projection(copy), _) = *entry {
                self.tables.types.reuse_definition(copy);
            }
            entry.clone()
        });
        let kept = Kept {
            text: kept.text,
            places,
            reads: reads.collect(),
            reused: true,
        };
        let module = self.tables.result_module(result).index();
        self.tables.restore_facts(self.modules, result, |span| {
            move_span(result.definition(), span, &shifts);
        });
        let checks = &mut self.tables.module_checks[module];
        let current = &mut self.tables.dependencies[module].snapshot;
        match result {
            Checking::Declaration(copy) if copy.arguments == ConstArguments::NONE => {
                let index = copy.definition.index as usize;
                checks.declarations[index] = previous.declarations[index].clone();
                if let Some(parts) = snapshot.open_parts.get(&copy.definition.index) {
                    current
                        .open_parts
                        .insert(copy.definition.index, Arc::clone(parts));
                }
            }
            Checking::Declaration(copy) => {
                checks.copies.insert(copy, previous.copies[&copy]);
            }
            Checking::Body(_) => {}
        }
        for mut diagnostic in previous.diagnostics.for_check(result).cloned() {
            move_places(&mut diagnostic, &shifts);
            checks.diagnostics.push(result, diagnostic);
        }
        if let Some(mut uses) = previous.generic_uses.get(&result).cloned() {
            for used in &mut uses {
                self.tables.expansions.request(used);
                move_span(used.owner, &mut used.span, &shifts);
            }
            checks.generic_uses.insert(result, uses);
        }
        current.results.insert(result, kept);
    }

    /// Where each declaration owning a source position in this result begins.
    fn found_places(&self, module: ModuleId, result: Checking) -> Vec<(DefId, u32)> {
        let checks = &self.tables.module_checks[module.index()];
        let mut owners = vec![result.definition()]; // its facts are in its own text
        for diagnostic in checks.diagnostics.for_check(result) {
            owners.extend(places_of(diagnostic));
        }
        if let Some(uses) = checks.generic_uses.get(&result) {
            owners.extend(uses.iter().map(|used| used.owner));
        }
        owners.sort_by_key(|definition| (definition.module.index(), definition.index));
        owners.dedup();
        (owners.into_iter())
            .map(|definition| (definition, self.declaration_start(definition)))
            .collect()
    }

    /// Where `definition` begins now; 0 for a declaration that is gone.
    fn declaration_start(&self, definition: DefId) -> u32 {
        let module = &self.modules[definition.module.index()];
        (module.declarations.get(definition.index))
            .map_or(0, |entry| module.ast.decls.span(entry.declaration).start)
    }

    /// Moving a declaration shifts its labels together. Editing `fn Take`
    /// to `fn   Take` moves the name within it, so its label needs a fresh check.
    fn text_fingerprint(&self, result: Checking, places: &[(DefId, u32)]) -> Option<u64> {
        let mut hasher = DefaultHasher::new();
        for &(definition, _) in places {
            let module = &self.modules[definition.module.index()];
            let tree = &module.ast;
            let entry = module.declarations.get(definition.index)?;
            let own = definition == result.definition();
            if own {
                let attributes = tree.decls[entry.declaration].metadata().attributes;
                attributes.len().hash(&mut hasher);
                for attribute in tree.children.lists.items(attributes) {
                    let span = tree.children.attributes.span(attribute);
                    tree.file.slice(span).hash(&mut hasher);
                }
            }
            let signature = if own && matches!(result, Checking::Body(_)) {
                None
            } else {
                signature_text(tree, entry.declaration)
            };
            let text =
                signature.unwrap_or_else(|| tree.file.slice(tree.decls.span(entry.declaration)));
            text.hash(&mut hasher);
        }
        Some(hasher.finish())
    }

    /// A body is validated by its own result, including all its reads.
    fn fingerprint(&self, read: &Read) -> Option<u64> {
        Some(match read {
            Read::Result(Checking::Declaration(copy)) => self.declaration_fingerprint(*copy)?,
            Read::Result(Checking::Body(_)) | Read::Projection(_) => return None,
            Read::Found(module, owner, definition) => {
                let declared = &self.modules[definition.module.index()].declarations;
                let found = (declared.get(definition.index)).and_then(|entry| {
                    let file = &self.modules[definition.module.index()].ast.file;
                    let name = entry.name.text(file);
                    scope::name_of(self.modules, *module, *owner, name)
                });
                self.symbol_fingerprint(found)
            }
            Read::Name(module, owner, name) => {
                let found = scope::name_of(self.modules, *module, *owner, name);
                self.symbol_fingerprint(found)
            }
            Read::Names(module, owner) => {
                // A reader of the list may pick names by kind, as a
                // suggestion of a type does.
                let names = scope::names_of(self.modules, *module, *owner);
                let mut list: Vec<(&str, u64)> = names
                    .map(|(name, symbol)| (name, self.symbol_fingerprint(Some(symbol))))
                    .collect();
                list.sort_unstable();
                let mut hasher = DefaultHasher::new();
                list.hash(&mut hasher);
                hasher.finish()
            }
        })
    }

    /// A hash of which declaration or module a name stands for and that
    /// entry's text, or of its standing for nothing. The declaration's face
    /// is read apart, when the reader uses it (`Checking::Declaration`).
    fn symbol_fingerprint(&self, symbol: Option<Symbol>) -> u64 {
        let modules = self.modules;
        let mut hasher = DefaultHasher::new();
        symbol
            .map(|symbol| std::mem::discriminant(&symbol))
            .hash(&mut hasher);
        match symbol {
            None => {}
            Some(Symbol::Module(import)) => {
                let target = import.resolve(modules).module;
                modules[target.index()].path.hash(&mut hasher);
            }
            Some(
                Symbol::Function(definition)
                | Symbol::Type(definition)
                | Symbol::Constant(definition),
            ) => {
                definition.hash(&mut hasher);
                let module = &modules[definition.module.index()];
                let entry = module.declarations.entry(definition.index);
                // Whether a prelude name is seen reads its entry
                // (`scope::prelude_shares`).
                entry.hash_text(&module.ast.file, &mut hasher);
            }
            // Its payload is the enum's face, which its reader reads apart.
            Some(Symbol::Case { owner, place }) => (owner, place).hash(&mut hasher),
            Some(_) => {
                unreachable!("a name read stands for a module, a declaration or a case")
            }
        }
        hasher.finish()
    }

    /// Hash what a reader sees. A named type keeps its id across edits,
    /// so its members and layout matter too. Missing declaration slots prevent reuse.
    fn declaration_fingerprint(&self, copy: DeclarationCopy) -> Option<u64> {
        let definition = copy.definition;
        let module = &self.modules[definition.module.index()];
        let mut hasher = DefaultHasher::new();
        let entry = module.declarations.get(definition.index)?;
        let file = &module.ast.file;
        definition.index.hash(&mut hasher);
        entry.hash_text(file, &mut hasher);
        // A generic function's copies are worked out from its written
        // signature, which its own checked type does not all show: an `in`
        // naming a parameter of open type.
        if !entry.copy_parameters.is_empty()
            && let Some(written) = signature_text(&module.ast, entry.declaration)
        {
            written.hash(&mut hasher);
        }
        let checked = if copy.arguments == ConstArguments::NONE {
            let checks = &self.tables.module_checks[definition.module.index()];
            let declaration = checks.declarations[definition.index as usize].as_ref()?;
            let snapshot = &self.tables.dependencies[definition.module.index()].snapshot;
            if let Some(parts) = snapshot.open_parts.get(&definition.index) {
                parts.hash(&mut hasher);
            }
            if let Declaration::Constant(Some(constant)) = declaration {
                constant.hash(&mut hasher);
            }
            declaration.declared_type()
        } else if let Some(open) = self.tables.open_part_types.get(&copy) {
            // A failed projection must be requested again before a user
            // can reuse its error. Its diagnostics live only for this compile.
            open.parts.hash(&mut hasher);
            None
        } else {
            let ty = self.tables.checked_copy_type(copy);
            // A failed use must report its error again at the current call.
            if ty.is_some_and(|ty| self.tables.copy_failed(ty)) {
                return None;
            }
            ty
        };
        if let Some(ty) = checked {
            ty.hash(&mut hasher);
            // A struct's fields and an enum's payloads, with where each is
            // laid out, which a type holding it is laid out from.
            if let Some(target) = self.tables.types.distinct_target(ty) {
                target.hash(&mut hasher);
            }
            if let Type::Interface { methods, .. } = &self.tables.types[ty] {
                methods.hash(&mut hasher);
            } else {
                for part in self.tables.types.part_types(ty) {
                    part.hash(&mut hasher);
                }
                self.tables.types.representation(ty).hash(&mut hasher);
            }
        }
        Some(hasher.finish())
    }
}

/// The declarations that own a place of `diagnostic`, a label's or a fix's.
fn places_of(diagnostic: &Diagnostic) -> impl Iterator<Item = DefId> + '_ {
    let fixes = diagnostic
        .notes
        .iter()
        .flat_map(|note| &note.shown_edits)
        .map(|fix| &fix.at);
    let origins = diagnostic.label_sites().chain(fixes);
    origins.filter_map(|origin| match origin.owner {
        Owner::Declaration(definition) => Some(definition),
        Owner::File(_) => None,
    })
}

/// Moves each place of `diagnostic` owned by a declaration of `shifts` by
/// that declaration's bytes. A place lies in its owner's text, so it stays
/// in the file.
fn move_places(diagnostic: &mut Diagnostic, shifts: &[(DefId, i64)]) {
    let move_origin = |origin: &mut Origin| {
        if let Owner::Declaration(definition) = origin.owner {
            move_span(definition, &mut origin.span, shifts);
        }
    };
    for label in &mut diagnostic.labels {
        move_origin(&mut label.at);
    }
    for note in &mut diagnostic.notes {
        for edit in &mut note.shown_edits {
            move_origin(&mut edit.at);
        }
    }
}

/// Shift a fact, use or diagnostic by the movement of its declaration.
fn move_span(definition: DefId, span: &mut Span, shifts: &[(DefId, i64)]) {
    let Some(&(_, shift)) = shifts.iter().find(|&&(owner, _)| owner == definition) else {
        return;
    };
    let moved = |offset: u32| {
        let moved = i64::from(offset) + shift;
        usize::try_from(moved).expect("a place lies in its owner's text")
    };
    *span = Span::new(moved(span.start), moved(span.end));
}
