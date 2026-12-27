//! Checking assignments: the place written, and whether it can be.

use arena::Id;
use diagnostics::Diagnostic;
use model::semantic_types::TypeId;
use model::thir::Expr;
use model::thir::ExprKind;
use model::thir::Local;
use model::thir::Symbol;
use model::thir::Variable;
use source::Span;
use tree::ast;
use tree::operators::BinaryOp;

use crate::builder;
use crate::expression::borrows::PlaceUse;

impl builder::ThirBuilder<'_, '_, '_> {
    /// `target = value` or `target op= value`, with `=` or `op=` written at
    /// `op_span`, of type `void`; `None` after
    /// an error in the target or the value. Plain assignment into a
    /// variable's own storage keeps the value's temporaries as long as the
    /// variable, as `let` does. A place behind a pointer or slice does not
    /// own that storage.
    pub(crate) fn assign(
        &mut self,
        written_target: Id<ast::Expr>,
        op: Option<BinaryOp>,
        value: Id<ast::Expr>,
        op_span: Span,
    ) -> Option<Expr> {
        let Some(target) = self.assigned_place(written_target) else {
            self.add_expr(value, None); // for its own errors
            return None;
        };
        let (start, decider) = self.place_root(target);
        let variable = match self.body.exprs[start].kind {
            ExprKind::Variable(variable) => variable,
            // Behind a reference or pointer that a temporary or a constant holds.
            _ if decider.is_some() => self.place_variable(start),
            _ => {
                let message = self
                    .fixed_length(target)
                    .unwrap_or("cannot assign to a temporary value");
                let span = self.body.exprs.span(target);
                self.checker
                    .error(diagnostics::INVALID_ASSIGNMENT, message, span);
                self.add_expr(value, None);
                return None;
            }
        };
        // MIR checks that a variable declared without a value is set only once.
        let writable = (target == start && !self.body.variables[variable].initialized)
            || self.check_writable(target, variable, decider, PlaceUse::Assign);
        let ty = self.body.exprs[target].ty;
        let value = if let Some(op) = op {
            // An immutable binding may hold `&mut`, but a shared borrow blocks writes through it.
            let writable_path = decider.is_none() || writable;
            let right = self
                .check_binary_right(
                    op,
                    ty,
                    written_target,
                    value,
                    op_span,
                    Some(writable_path),
                    None,
                )
                .ok()?;
            self.body
                .add(right, self.checker.module().ast.exprs.span(value))
        } else {
            let value = self.add_required(value, ty);
            if decider.is_none() {
                self.body.keep_temporaries(value, variable);
            }
            value
        };
        Some(Expr {
            ty: TypeId::VOID,
            kind: ExprKind::Assign { target, op, value },
        })
    }

    /// Resolve the target even when it cannot be written, so the value is
    /// still checked against its type.
    fn assigned_place(&mut self, target: Id<ast::Expr>) -> Option<Id<Expr>> {
        let tree = &self.checker.module().ast;
        let target = tree.unparenthesized(target);
        let place = match tree.exprs[target] {
            ast::Expr::Selector { .. } | ast::Expr::Dereference(_) | ast::Expr::Index { .. } => {
                self.add_expr(target, None)
            }
            _ => {
                let variable = self.assigned_variable(target)?;
                let ty = self.body.variables[variable].ty;
                let kind = ExprKind::Variable(variable);
                self.body.add(Expr { ty, kind }, tree.exprs.span(target))
            }
        };
        // Its error was reported, or what it sets, each copy decides.
        if let ExprKind::Invalid(_) | ExprKind::Undecided = self.body.exprs[place].kind {
            return None;
        }
        Some(place)
    }

    /// The variable that `target` names, reporting a target that is not a
    /// variable.
    pub(super) fn assigned_variable(&mut self, target: Id<ast::Expr>) -> Option<Id<Variable>> {
        let tree = &self.checker.module().ast;
        let span = tree.exprs.span(target);
        let symbol = match tree.exprs[target] {
            ast::Expr::Name { .. } => self.resolve(span)?,
            ast::Expr::Path(path) => self.checker.resolve_value_path(path)?.0,
            // `*p = x;`: reported as a type, with the `p.*` help.
            ast::Expr::Type(_) => {
                self.add_expr(target, None);
                return None;
            }
            _ => {
                self.checker
                    .not_supported(span, "assignments to targets other than names");
                return None;
            }
        };
        let name = tree.file.slice(span);
        let (declared_in, declared) = match symbol {
            Symbol::Local(Local::Variable(variable)) => return Some(variable),
            Symbol::Local(Local::Constant(constant)) => (
                self.checker.current_declaration(),
                self.body.constants.span(constant),
            ),
            Symbol::Constant(definition) => {
                let (declared, _) = model::program::declared_name(self.checker.modules, definition);
                (definition, declared.span)
            }
            _ => {
                let message = format!("cannot assign to `{name}`, which is not a variable");
                self.checker
                    .error(diagnostics::INVALID_ASSIGNMENT, message, span);
                return None;
            }
        };
        self.checker.report(
            Diagnostic::new(
                diagnostics::CONSTANT_REASSIGNMENT,
                format!("cannot assign to constant `{name}`"),
            )
            .label(self.checker.current_declaration(), span, "")
            .label(declared_in, declared, "declared as a constant here"),
        );
        None
    }
}
