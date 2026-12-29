//! Checking assignments: the place written, and whether it can be.

use arena::Id;
use diagnostics::Diagnostic;
use model::semantic_types::TypeId;
use model::thir::Expr;
use model::thir::ExprKind;
use model::thir::Local;
use model::thir::Stmt;
use model::thir::Symbol;
use source::Span;
use tree::ast;
use tree::operators::BinaryOp;

use crate::builder;
use crate::expression::borrows::Storage;

impl builder::ThirBuilder<'_, '_, '_> {
    /// Always check the right side, even when the place cannot be written.
    pub(crate) fn assign(
        &mut self,
        written_target: Id<ast::Expr>,
        op: Option<BinaryOp>,
        value: Id<ast::Expr>,
        op_span: Span,
    ) -> Expr {
        let Some((target, storage)) = self.assigned_place(written_target) else {
            let value = self.add_expr(value, None);
            return self.body.failed_expr(TypeId::INVALID, &[value.into()]);
        };
        let writable = storage.and_then(|storage| self.writable_target(target, storage));
        let binding = match storage {
            Some(Storage::Binding(variable)) => Some(variable),
            _ => None,
        };
        let ty = self.body.exprs[target].ty;
        let value = if let Some(op) = op {
            // A binding may hold a mutable reference even if it cannot be reassigned.
            let writable_path = binding.is_some() || writable.is_some();
            let right = self.check_binary_right(
                op,
                ty,
                written_target,
                value,
                op_span,
                Some(writable_path),
                None,
            );
            let span = self.checker.module().ast.exprs.span(value);
            let right = right.unwrap_or_else(|failed| {
                let used = self.body.add(failed, span);
                self.body.failed_expr(TypeId::INVALID, &[used.into()])
            });
            self.body.add(right, span)
        } else {
            self.add_required(value, ty)
        };
        if let Some(write) = self.body.assign(writable, op, value, binding) {
            return write;
        }
        self.failed_assignment(target, value)
    }

    /// Keep the value's effects before locating the target, without moving or writing it.
    fn failed_assignment(&mut self, target: Id<Expr>, value: Id<Expr>) -> Expr {
        let span = self.body.exprs.span(target);
        let block = self.add_block(span, |builder| {
            let at = builder.body.exprs.span(value);
            let mut effects = vec![builder.body.add(Stmt::Expression(value), at)];
            if !matches!(builder.body.exprs[target].kind, ExprKind::Variable(_)) {
                effects.push(builder.body.add(Stmt::Prepare(target), span));
            }
            effects
        });
        Expr {
            ty: TypeId::INVALID,
            kind: ExprKind::Block(block),
        }
    }

    /// A bad index can leave a typed target without storage. For `a[9] = true`
    /// the element type still tells us whether `true` fits.
    #[deny(
        clippy::wildcard_enum_match_arm,
        clippy::match_wildcard_for_single_variants
    )]
    fn assigned_place(&mut self, target: Id<ast::Expr>) -> Option<(Id<Expr>, Option<Storage>)> {
        let tree = &self.checker.module().ast;
        let target = tree.unparenthesized(target);
        let span = tree.exprs.span(target);
        let place = match tree.exprs[target] {
            ast::Expr::Selector { .. } | ast::Expr::Dereference(_) | ast::Expr::Index { .. } => {
                self.add_expr(target, None)
            }
            ast::Expr::Name { .. } => {
                let symbol = self.resolve(span)?;
                self.assigned_variable(symbol, span)?
            }
            ast::Expr::Path(path) => {
                let (symbol, _) = self.checker.resolve_value_path(path)?;
                self.assigned_variable(symbol, span)?
            }
            // `*p = x;`: reported as a type, with the `p.*` help.
            ast::Expr::Type(_) => {
                self.add_expr(target, None);
                return None;
            }
            ast::Expr::Number
            | ast::Expr::None
            | ast::Expr::Bool(_)
            | ast::Expr::String(_)
            | ast::Expr::Cast { .. }
            | ast::Expr::Binary { .. }
            | ast::Expr::Unary { .. }
            | ast::Expr::Reference { .. }
            | ast::Expr::Call { .. }
            | ast::Expr::Spread(_)
            | ast::Expr::Parentheses(_)
            | ast::Expr::ArrayLiteral(_)
            | ast::Expr::Tuple(_)
            | ast::Expr::CaseTest { .. }
            | ast::Expr::Char { .. }
            | ast::Expr::OrElse { .. }
            | ast::Expr::Return(_)
            | ast::Expr::Panic(_)
            | ast::Expr::Break
            | ast::Expr::Continue
            | ast::Expr::Block(_)
            | ast::Expr::If { .. }
            | ast::Expr::Match { .. }
            | ast::Expr::Assign { .. }
            | ast::Expr::Unsafe(_)
            | ast::Expr::Pipe { .. }
            | ast::Expr::Print { .. }
            | ast::Expr::Range(_)
            | ast::Expr::RawAddress(_)
            | ast::Expr::StructLiteral { .. }
            | ast::Expr::TypedLiteral { .. }
            | ast::Expr::PathValue { .. }
            | ast::Expr::Invalid => {
                self.checker
                    .not_supported(span, "assignments to targets other than names");
                return None;
            }
        };
        let checked = &self.body.exprs[place];
        if checked.ty == TypeId::INVALID || matches!(checked.kind, ExprKind::Undecided) {
            return None;
        }
        if checked.is_invalid() {
            return Some((place, None));
        }
        let Some(storage) = self.existing_storage(place) else {
            let message = self
                .fixed_length(place)
                .unwrap_or("cannot assign to a temporary value");
            self.checker.error(
                diagnostics::INVALID_ASSIGNMENT,
                message,
                self.body.exprs.span(place),
            );
            return None;
        };
        Some((place, Some(storage)))
    }

    /// Resolve a named destination and point back to the declaration of a constant.
    fn assigned_variable(&mut self, symbol: Symbol, span: Span) -> Option<Id<Expr>> {
        let name = self.checker.module().ast.file.slice(span);
        let (declared_in, declared) = match symbol {
            Symbol::Local(Local::Variable(variable)) => {
                let ty = self.body.variables[variable].ty;
                let kind = ExprKind::Variable(variable);
                return Some(self.body.add(Expr { ty, kind }, span));
            }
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
