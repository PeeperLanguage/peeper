//! At module completion, save the inputs and source locations of each
//! finished check. The driver uses these edges to group dependent results.

use std::path::{Path, PathBuf};
use std::sync::Arc;

use check::ModuleChecks;
use ids::{DefId, ModuleId};
use model::program::Module;

use super::{Kept, ModuleResolution, Reuse, Snapshot};

fn resolved_imports(modules: &[Module], module: ModuleId) -> impl Iterator<Item = &Path> {
    modules[module.index()]
        .imports
        .iter()
        .map(|import| modules[import.module.index()].ast.file.disk_path())
}

impl Snapshot {
    /// The same source can resolve imports differently after a project edit.
    /// Even another module's saved copies may depend on those imports.
    pub(super) fn resolution_changed(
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
}

impl Reuse<'_> {
    /// Fingerprint a module once all its inputs have settled.
    pub(crate) fn finish_module(&mut self, module: ModuleId) {
        if let Some(index) = self.index.as_deref_mut() {
            index.finish_module(module);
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
            let places: Vec<_> = self.tables.module_checks[module.index()]
                .source_owners(result)
                .into_iter()
                .map(|owner| (owner, self.declaration_start(owner)))
                .collect();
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

    /// Where `definition` begins now; 0 for a declaration that is gone.
    pub(super) fn declaration_start(&self, definition: DefId) -> u32 {
        let module = &self.modules[definition.module.index()];
        (module.declarations.get(definition.index))
            .map_or(0, |entry| module.ast.decls.span(entry.declaration).start)
    }
}
