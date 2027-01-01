//! Following a pointer to a place, explicitly or as part of another operation.

use arena::Id;
use diagnostics::Diagnostic;
use model::semantic_types::{Type, TypeId};
use model::thir::{Expr, ExprKind};
use source::Span;
use tree::ast;

use crate::core::builder;

/// A raw read can violate both rules at once. Only a real dereference reports them.
#[derive(Clone, Copy)]
pub(crate) struct Pointee {
    pub(super) ty: TypeId,
    needs_unsafe: bool,
    loan: Option<&'static str>,
}

impl Pointee {
    pub(super) fn denied(self) -> bool {
        self.needs_unsafe || self.loan.is_some()
    }
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// `reference.*`, written at `span`: the value a reference, an interface
    /// reference or a typed raw pointer points to.
    pub(super) fn check_dereference(&mut self, reference: Id<ast::Expr>, span: Span) -> Expr {
        let reference = self.add_expr(reference, None);
        let ty = self.body.exprs[reference].ty;
        if let Some(target) = self.checker.tables.types[ty].pointee() {
            let target = self.check_pointee(reference, target);
            return self.dereference(reference, target);
        }
        let types = &self.checker.tables.types;
        if types[ty].is_decided_per_copy() {
            return Expr::UNDECIDED;
        }
        if ty == TypeId::INVALID {
            return Expr::INVALID;
        }
        let message = format!(
            "`.*` needs a reference or a typed raw pointer, found `{}`",
            self.checker.type_text(ty)
        );
        let owner = self.checker.current_declaration();
        let mut error =
            Diagnostic::new(diagnostics::INVALID_OPERATION, message).label(owner, span, "");
        if let Some(help) = self.lend_again_help(reference) {
            error = error.help(help);
        }
        self.checker.report(error);
        Expr::INVALID
    }

    /// `*Node` can name an unfinished type. Resolve it on access, before
    /// deciding whether the operation needs to read through the pointer.
    pub(in crate::core) fn check_pointee(&mut self, value: Id<Expr>, target: TypeId) -> Pointee {
        let ty = self
            .checker
            .value_type_at(target, self.body.exprs.span(value));
        self.pointee(self.body.exprs[value].ty, ty)
    }

    pub(super) fn pointee(&self, source: TypeId, ty: TypeId) -> Pointee {
        let raw = matches!(self.checker.tables.types[source], Type::RawPointer { .. });
        Pointee {
            ty,
            needs_unsafe: raw && !self.in_unsafe,
            loan: if raw {
                self.checker.pointer_loan(ty)
            } else {
                None
            },
        }
    }

    /// `value`, or what it refers to when it is a reference or a typed raw
    /// pointer, added at `span`: a field or an element is reached through
    /// the pointer, and a reference lent again lends what it refers to.
    pub(crate) fn through_pointer(&mut self, value: Id<Expr>, span: Span) -> Id<Expr> {
        let target = self.checker.tables.types[self.body.exprs[value].ty]
            .pointee()
            .map(|ty| self.check_pointee(value, ty));
        self.place_at(value, target, span)
    }

    /// Follow an already checked pointer only when the value is needed.
    pub(in crate::core) fn place_at(
        &mut self,
        value: Id<Expr>,
        target: Option<Pointee>,
        span: Span,
    ) -> Id<Expr> {
        let Some(target) = target else {
            return value;
        };
        let referred = self.dereference(value, target);
        self.body.add(referred, span)
    }

    /// What `reference`, whose type refers to `target`, refers to: a place.
    fn dereference(&mut self, reference: Id<Expr>, target: Pointee) -> Expr {
        let span = self.body.exprs.span(reference);
        if target.needs_unsafe && target.ty != TypeId::INVALID {
            self.checker.error(
                diagnostics::UNSAFE_OPERATION,
                "following a raw pointer is allowed only in `unsafe` code",
                span,
            );
        }
        let ty = match target.loan {
            Some(loan) => self.checker.pointer_error(loan, span),
            None => target.ty,
        };
        self.make_place(reference);
        Expr {
            ty,
            kind: ExprKind::Dereference(reference),
        }
    }
}
