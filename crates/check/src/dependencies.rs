//! Inputs a check uses. The optional consumer decides what to retain across edits.

use ids::DeclarationCopy;
use model::program::Module;
use model::semantic_types::TypeId;
use resolve::Lookup;

use crate::{Checker, Checking, Tables};

/// A session can retain dependencies without collecting any editor facts.
pub trait Sink {
    fn begin(&mut self, tables: &Tables, result: Checking);
    fn lookup(&mut self, tables: &Tables, lookup: Lookup<'_>);
    fn result(&mut self, tables: &Tables, used: Checking);
    fn selected_type(&mut self, tables: &Tables, ty: TypeId);
    fn copy_type(&mut self, tables: &Tables, ty: TypeId);
    fn resumed(&mut self, copy: DeclarationCopy);
    /// The first use of `Box<i32, U>` supplies its inputs to later readers too.
    fn projection(&mut self, tables: &Tables, given: DeclarationCopy, fresh: bool);
    fn open_parts(
        &mut self,
        tables: &Tables,
        modules: &[Module],
        source: DeclarationCopy,
        named: TypeId,
        generic_declaration: bool,
        parts: &mut dyn ExactSizeIterator<Item = Option<TypeId>>,
    );
}

impl Checker<'_, '_> {
    /// Only the declaration's own `Box<T, U>` describes it for every caller.
    pub(crate) fn record_open_parts(
        &mut self,
        named: TypeId,
        mut parts: impl ExactSizeIterator<Item = Option<TypeId>>,
    ) {
        let frame = *self.frame();
        if let Some(reads) = self.services.dependencies() {
            reads.open_parts(
                self.tables,
                self.modules,
                frame.source,
                named,
                frame.is_generic_declaration(),
                &mut parts,
            );
        }
    }
}
