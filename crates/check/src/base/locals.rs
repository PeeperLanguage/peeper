//! Checking `let` and `const` statements: the variable or constant each
//! declares, and its value.

use arena::Id;
use diagnostics::Diagnostic;

use model::semantic_types;
use model::thir;
use source::Span;
use tree::ast;

use crate::base::builder;

impl builder::ThirBuilder<'_, '_, '_> {
    /// `let mut name: ty = value;`. The variable is declared after its value is
    /// checked, so the value cannot use it, and is visible from
    /// `visible_from` (`thir::Variable::visible_from`).
    pub(crate) fn check_let_statement(
        &mut self,
        mutable: bool,
        name: ast::Ident,
        ty: Option<Id<ast::Type>>,
        value: Option<Id<ast::Expr>>,
        visible_from: Option<u32>,
    ) -> thir::Stmt {
        let declared = ty.map(|ty| self.checker.resolve_value_type(ty));
        let initialized = value.is_some();
        let (ty, value) = match (declared, value) {
            (Some(ty), value) => (ty, value.map(|value| self.add_required(value, ty))),
            (None, Some(value)) => {
                let value = self.add_expr(value, None);
                if self.reports_no_value(value, "bind") {
                    (semantic_types::TypeId::INVALID, None)
                } else {
                    (self.body.exprs[value].ty, Some(value))
                }
            }
            (None, None) => {
                let text = name.text(&self.checker.module().ast.file);
                let message = format!("`{text}` needs a type or a value");
                self.checker
                    .error(diagnostics::MISSING_TYPE, message, name.span);
                (semantic_types::TypeId::INVALID, None)
            }
        };
        let declared_variable = thir::Variable {
            ty,
            mutable,
            initialized,
            scope: self.block,
            kept_by: None,
            visible_from: None,
            name: Some(name.text(&self.checker.module().ast.file).into()),
        };
        let text = name.text(&self.checker.module().ast.file);
        if let Some(&position) = self.innermost.get(text)
            && position < self.block_start
            && let thir::Local::Variable(outer) = self.names[position].local
            && self.body.variables[outer].mutable
        {
            // Likely meant as `x = ...`: the outer local stays unchanged.
            let owner = self.checker.current_declaration();
            self.checker.report(
                Diagnostic::new(
                    diagnostics::HIDDEN_MUTABLE,
                    format!("this `let` hides the outer `mut {text}`"),
                )
                .label(
                    owner,
                    name.span,
                    format!("a new `{text}`, only inside this block"),
                )
                .label(
                    owner,
                    self.body.variables.span(outer),
                    format!("the outer `{text}`, declared `mut` here"),
                )
                .help(
                    format!("to change the outer `{text}`, write `{text} = ...` without `let`"),
                    Vec::new(),
                ),
            );
        }
        let variable = self.body.add(declared_variable, name.span);
        if let Some(value) = value {
            self.body.keep_temporaries(value, variable);
        }
        self.declare(name, thir::Local::Variable(variable), visible_from);
        thir::Stmt::Let { variable, value }
    }

    /// The variable `name` of the current block, visible from
    /// `visible_from`, which a statement the checker writes there sets: a
    /// loop's variable, set each pass, or a name a pattern gives.
    pub(crate) fn declare_block_variable(
        &mut self,
        ty: semantic_types::TypeId,
        name: ast::Ident,
        mutable: bool,
        visible_from: u32,
    ) -> Id<thir::Variable> {
        let variable = self.body.add(
            thir::Variable {
                ty,
                mutable,
                initialized: true,
                scope: self.block,
                kept_by: None,
                visible_from: None,
                name: Some(name.text(&self.checker.module().ast.file).into()),
            },
            name.span,
        );
        self.declare(name, thir::Local::Variable(variable), Some(visible_from));
        variable
    }

    /// `const name: ty = value;`: a name for a value known at compile time.
    /// Without a type, the constant takes its value's type. Gives it as the
    /// check knows it (`known_constant`), or `None` after an error.
    pub(crate) fn check_const_statement(
        &mut self,
        declaration: Id<ast::Decl>,
    ) -> Option<(semantic_types::CheckedConstant, Option<Id<thir::Expr>>)> {
        let ast::Decl::Const {
            name, ty, value, ..
        } = self.checker.module().ast.decls[declaration]
        else {
            unreachable!("`{declaration:?}` is a const declaration")
        };
        let declared = ty.map(|ty| self.checker.resolve_value_type(ty));
        let Some(value) = value else {
            let text = name.text(&self.checker.module().ast.file);
            let message = format!("constant `{text}` needs a value");
            self.checker
                .error(diagnostics::INVALID_OPERATION, message, name.span);
            return None;
        };
        let checked = self.check_in_constant(|builder| match declared {
            Some(ty) => builder.check_required(value, ty),
            None => builder.check_expr(value, None),
        });
        let span = self.checker.module().ast.exprs.span(value);
        self.known_constant(checked, span)
    }

    /// A value evaluated on its own cannot leave an enclosing function or loop.
    pub(crate) fn check_in_constant(
        &mut self,
        check: impl FnOnce(&mut Self) -> thir::Expr,
    ) -> thir::Expr {
        let outer = std::mem::replace(&mut self.in_constant, true);
        self.leave_targets.push(builder::LeaveTarget::ConstantValue);
        let checked = self.check_for_evaluation(check);
        self.leave_targets.pop();
        self.in_constant = outer;
        checked
    }

    /// Reject evaluation after an error in this expression. A declaration
    /// checked on the way files its own errors under its own result.
    pub(crate) fn check_for_evaluation(
        &mut self,
        check: impl FnOnce(&mut Self) -> thir::Expr,
    ) -> thir::Expr {
        let by = self.checker.frame().result;
        let module = self.checker.tables.result_module(by).index();
        let before = self.checker.tables.module_checks[module]
            .emitted_diagnostics()
            .len();

        // A failed binding inside this initializer blocks it. An earlier
        // sibling's failure belongs to the enclosing body alone.
        let outer_errors = std::mem::take(&mut self.body.has_errors);
        let checked = check(self);
        let failed = self.body.has_errors
            || self.checker.tables.module_checks[module]
                .diagnostics
                .has_error_since(by, before);
        self.body.has_errors |= outer_errors;
        if failed {
            return thir::Expr::INVALID;
        }
        checked
    }

    /// Resolve a checked value at a compile-time demand. An open check rejects
    /// required runtime reads; the concrete copy evaluates conditional reads.
    pub(crate) fn known_constant(
        &mut self,
        checked: thir::Expr,
        span: Span,
    ) -> Option<(semantic_types::CheckedConstant, Option<Id<thir::Expr>>)> {
        if checked.is_invalid() {
            return None; // reported
        }
        let ty = checked.ty;
        let known =
            |value| semantic_types::CheckedConstant::Known(semantic_types::Constant { ty, value });
        if let thir::ExprKind::Constant(value) = checked.kind {
            return Some((known(value), None));
        }
        let types = &self.checker.tables.types;
        let (per_copy, captures, temporaries) = self.body.expression_variables(&checked, types);
        if per_copy {
            if let Some(&variable) = captures.first() {
                self.checker
                    .report_runtime_constant_read(self.body.variables.span(variable), span);
                return None;
            }
            return Some((semantic_types::CheckedConstant::PerCopy(ty), None));
        }
        if ty == semantic_types::TypeId::VOID {
            self.checker.error(
                diagnostics::INVALID_OPERATION,
                "this value cannot be worked out at compile time",
                span,
            );
            return None;
        }
        let expression = self.body.add(checked, span);
        let run = self
            .checker
            .evaluate_constant(self.body, expression, &captures, &temporaries)?;
        let constant = known(run.value);
        let Some(&(first, ..)) = run.capture_uses.first() else {
            return Some((constant, None));
        };
        // A standalone constraint has no enclosing body to check these uses.
        if matches!(
            self.leave_targets[..],
            [builder::LeaveTarget::ConstantValue]
        ) {
            self.checker
                .report_runtime_constant_read(self.body.variables.span(captures[first]), span);
            return None;
        }
        let uses = run
            .capture_uses
            .into_iter()
            .map(|(index, at, usage)| (captures[index], at, usage))
            .collect();
        let effects = thir::Expr {
            ty: semantic_types::TypeId::VOID,
            kind: thir::ExprKind::CaptureUses(uses),
        };
        Some((constant, Some(self.body.add(effects, span))))
    }
}
