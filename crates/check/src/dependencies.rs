//! Inputs a check uses. The optional consumer decides what to retain across edits.

use std::hash::{Hash, Hasher};

use diagnostics::Diagnostic;
use ids::{ConstArguments, DeclarationCopy, DefId};
use model::program::Module;
use model::semantic_types::{Type, TypeId, Types};
use resolve::Lookup;
use source::Owner;

use crate::core::results::Declaration;
use crate::{Checker, Checking, ModuleChecks, Tables};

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

impl ModuleChecks {
    /// A cycle needs its original checking order. A failed copy reports
    /// its constraints at each new use.
    pub fn requires_recheck(&self, result: Checking, types: &Types) -> bool {
        self.diagnostics
            .for_check(result)
            .any(|diagnostic| diagnostic.code == diagnostics::CIRCULAR_DEPENDENCY)
            || self
                .copies
                .get(&result.copy())
                .is_some_and(|&ty| copy_failed(types, ty))
    }

    /// A result can mention another declaration in a label, a fix or a generic use.
    pub fn source_owners(&self, result: Checking) -> Vec<DefId> {
        let mut owners = vec![result.definition()];
        for diagnostic in self.diagnostics.for_check(result) {
            owners.extend(places_of(diagnostic));
        }
        if let Some(uses) = self.generic_uses.get(&result) {
            owners.extend(uses.iter().map(|used| used.owner));
        }
        owners.sort_by_key(|definition| (definition.module.index(), definition.index));
        owners.dedup();
        owners
    }
}

/// Preview edits move with their source even when no automatic fix is available.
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

/// A failed function can still have enough signature information to check its body.
fn copy_failed(types: &Types, ty: TypeId) -> bool {
    ty == TypeId::INVALID
        || matches!(types[ty], Type::Function { .. }) && types.function_signature(ty).is_none()
}

impl Tables {
    /// Hash what a reader can use. Stable type IDs can hide changes to
    /// fields, layout or methods. An unchecked slot has no comparable result.
    pub fn hash_checked_declaration(
        &self,
        copy: DeclarationCopy,
        hasher: &mut impl Hasher,
    ) -> Option<()> {
        let definition = copy.definition;
        let checked = if copy.arguments == ConstArguments::NONE {
            let checks = &self.module_checks[definition.module.index()];
            let declaration = checks.declarations[definition.index as usize].as_ref()?;
            if let Declaration::Constant(Some(constant)) = declaration {
                constant.hash(hasher);
            }
            declaration.declared_type()
        } else if let Some(open) = self.open_part_types.get(&copy) {
            // A failed projection must be requested again before a user
            // can reuse its error. Its diagnostics live only for this compile.
            open.hash(hasher);
            None
        } else {
            let ty = self.checked_copy_type(copy);
            // A failed use must report its error again at the current call.
            if ty.is_some_and(|ty| copy_failed(&self.types, ty)) {
                return None;
            }
            ty
        };
        if let Some(ty) = checked {
            ty.hash(hasher);
            if let Some(target) = self.types.distinct_target(ty) {
                target.hash(hasher);
            }
            if let Type::Interface { methods, .. } = &self.types[ty] {
                methods.hash(hasher);
            } else {
                for part in self.types.part_types(ty) {
                    part.hash(hasher);
                }
                self.types.representation(ty).hash(hasher);
            }
        }
        Some(())
    }
}
