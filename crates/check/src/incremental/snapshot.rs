//! At module completion, save the inputs and source locations of each
//! finished check. The driver uses these edges to group dependent results.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use diagnostics::Diagnostic;
use ids::{DefId, ModuleId};
use model::program::Module;
use source::Owner;

use super::{Kept, ModuleResolution, Read, Reuse, Snapshot};
use crate::{Checking, ModuleChecks};

fn resolved_imports(modules: &[Module], module: ModuleId) -> impl Iterator<Item = &Path> {
    modules[module.index()]
        .imports
        .iter()
        .map(|import| modules[import.module.index()].ast.file.disk_path())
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

impl Reuse<'_, '_> {
    /// Fingerprint a module once all its inputs have settled.
    pub fn finish_module(&mut self, module: ModuleId) {
        if let Some(observer) = self.observer.as_deref_mut() {
            observer.finish_module(module);
        }
        let reads = std::mem::take(&mut self.tracking.modules[module.index()].reads);
        for (result, keys) in reads {
            // Keep interrupted checks settled for later importers in this
            // compile. Their signatures and bodies cannot be reused apart.
            if self.tracking.interrupted(self.tables, result.copy()) {
                self.tracking.modules[module.index()]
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
            self.tracking.modules[module.index()]
                .snapshot
                .results
                .insert(result, kept);
        }
        self.tracking.modules[module.index()].snapshot.resolution = Some(ModuleResolution {
            path: self.modules[module.index()].path.clone(),
            imports: resolved_imports(self.modules, module)
                .map(Path::to_owned)
                .collect(),
        });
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
    pub(super) fn declaration_start(&self, definition: DefId) -> u32 {
        let module = &self.modules[definition.module.index()];
        (module.declarations.get(definition.index))
            .map_or(0, |entry| module.ast.decls.span(entry.declaration).start)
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
