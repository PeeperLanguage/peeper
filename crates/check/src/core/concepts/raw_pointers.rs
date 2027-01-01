//! Raw pointers in the checker. The checker gives a `Type::RawPointer` and an
//! `ExprKind::Address`, so the phases after it know nothing of this file. A
//! pointer's operations (`==`, `rawptr + usize`), `.*` through it and `none`
//! read that checked type wherever they are checked.

use arena::Id;
use model::semantic_types::{Type, TypeId};
use source::Span;
use tree::ast;

use crate::Checker;

/// The type `rawptr`, or `*target`, written at `span`.
pub(crate) fn resolve_pointer_type(
    checker: &mut Checker<'_, '_>,
    target: Option<Id<ast::Type>>,
    span: Span,
) -> TypeId {
    let Some(written) = target else {
        return TypeId::RAWPTR;
    };
    // A pointer only names its target, so a struct can point to itself.
    // shortcut: `*[2]Node` or `*Alias` of `Node` in `Node` is a cycle, as
    // an array's element and an alias's target are complete, and so is
    // any cycle through such a pointer; let them stay names too if a
    // program needs it.
    let resolved = checker.resolve_type(written);
    let Some(target) = checker.element_type(resolved) else {
        return TypeId::INVALID;
    };
    let named = checker.tables.types.identity(target);
    if named.borrows().is_some() || checker.is_interface(named) {
        return checker.pointer_error(checker.loan_holder_text(named), span);
    }
    checker.tables.types.intern(Type::RawPointer {
        target: Some(target),
    })
}

impl Checker<'_, '_> {
    /// Reading a pointer requires the whole layout, including loans inside fields.
    pub(in crate::core) fn pointer_loan(&self, target: TypeId) -> Option<&'static str> {
        let types = &self.tables.types;
        types
            .holds_loans(target)
            .map(|_| self.loan_holder_text(&types[target]))
    }

    pub(in crate::core) fn pointer_error(&mut self, loan: &str, span: Span) -> TypeId {
        self.not_supported(span, &format!("raw pointers to {loan}"))
    }
}
