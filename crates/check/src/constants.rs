//! Check expressions required to be constant and ask the session for their values.

use arena::Id;
use diagnostics::Diagnostic;
use eval::interpreter;
use model::entries;
use model::semantic_types;
use model::thir;
use source::Span;
use tree::ast;

use crate::Checker;
use crate::builder;
use crate::concepts::leaving;

impl builder::ThirBuilder<'_, '_, '_> {
    /// `const name: ty = value;`: a name for a value known at compile time.
    /// Without a type, the constant takes its value's type. Gives it as the
    /// check knows it (`known_constant`), or `None` after an error.
    pub(crate) fn check_const_initializer(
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
        let outer = std::mem::replace(&mut self.evaluation, builder::Evaluation::Constant);
        self.leave_targets.push(builder::LeaveTarget::ConstantValue);
        let checked = self
            .check_for_evaluation(check)
            .unwrap_or(thir::Expr::INVALID);
        self.leave_targets.pop();
        self.evaluation = outer;
        checked
    }

    /// A reported error bars evaluation, but the caller may still need the
    /// operands for flow. Errors in other declarations belong to their checks.
    pub(crate) fn check_for_evaluation(
        &mut self,
        check: impl FnOnce(&mut Self) -> thir::Expr,
    ) -> Result<thir::Expr, thir::Expr> {
        let by = self.checker.frame().result;
        let module = self.checker.tables.result_module(by).index();
        let before = self.checker.tables.module_checks[module]
            .emitted_diagnostics()
            .len();

        // A failed binding inside this initializer blocks it. An earlier
        // sibling's failure belongs to the enclosing body alone.
        let outer_errors = std::mem::take(&mut self.body.has_errors);
        let mut checked = check(self);
        let failed = self.body.has_errors;
        self.body.has_errors |= outer_errors;
        if self.checker.tables.module_checks[module]
            .diagnostics
            .has_error_since(by, before)
        {
            return Err(checked);
        }
        if failed {
            // An unsettled width blocks evaluation of `1 + x`, but it still needs x.
            checked.ty = semantic_types::TypeId::INVALID;
        }
        Ok(checked)
    }

    /// A generic copy or a missing argument can leave a calculation undecided.
    /// Only a read required on every path rules out a constant already.
    pub(crate) fn check_constant_reads(
        &mut self,
        required: &[Id<thir::Variable>],
        span: Span,
    ) -> Option<()> {
        for &variable in required {
            if self.body.variables[variable].ty != semantic_types::TypeId::INVALID {
                self.checker
                    .report_runtime_constant_read(self.body.variables.span(variable), span);
                return None;
            }
        }
        Some(())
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
        let (evaluation, captures, temporaries) = self.body.expression_variables(&checked, types);
        match evaluation {
            thir::EvaluationStatus::Ready => {}
            thir::EvaluationStatus::Deferred => {
                self.check_constant_reads(&captures, span)?;
                return Some((semantic_types::CheckedConstant::PerCopy(ty), None));
            }
            thir::EvaluationStatus::OuterJump(id) => {
                let exprs = &self.body.exprs;
                leaving::report_constant_jump(self.checker, &exprs[id].kind, exprs.span(id));
                return None;
            }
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

impl Checker<'_, '_> {
    /// The value of the checked expression `expression` of `body`, run at
    /// compile time by the session; `None` when it cannot be, reported.
    fn evaluate_constant(
        &mut self,
        body: &thir::Body,
        expression: Id<thir::Expr>,
        captures: &[Id<thir::Variable>],
        temporaries: &[Id<thir::Variable>],
    ) -> Option<interpreter::Evaluation> {
        let definition = self.current_declaration();
        let ran = self.evaluator.evaluate(
            self.tables,
            definition,
            body,
            expression,
            captures,
            temporaries,
        );
        match ran {
            Ok(value) => value,
            Err(failure) => {
                self.report_const_failure(body, expression, captures, failure);
                None
            }
        }
    }

    /// Report a failed run at the demand and the operation that stopped it.
    fn report_const_failure(
        &mut self,
        body: &thir::Body,
        expression: Id<thir::Expr>,
        captures: &[Id<thir::Variable>],
        failure: interpreter::Failure,
    ) {
        let span = body.exprs.span(expression);
        let (place, message) = 'failed: {
            let (callee, place) = match failure {
                interpreter::Failure::RuntimeVariable { index } => {
                    self.report_runtime_constant_read(body.variables.span(captures[index]), span);
                    return;
                }
                interpreter::Failure::Stopped {
                    message,
                    function,
                    span,
                } => {
                    break 'failed ((function, span), message);
                }
                interpreter::Failure::NoMir {
                    callee,
                    function,
                    span,
                } => (callee, (function, span)),
            };
            // Another copy of a function being checked is no cycle.
            if let Some(start) = (self.tables.stack.iter()).position(|frame| frame.source == callee)
            {
                self.report_cycle(start, span);
                return;
            }
            if model::program::entry(self.modules, callee.definition)
                .function()
                .runs
                == entries::Runs::Body
            {
                return; // its error was reported
            }
            let message = "an `extern` function cannot run at compile time";
            (place, message.to_string())
        };
        let complaint = if matches!(body.exprs[expression].kind, thir::ExprKind::Call { .. }) {
            "this call cannot be evaluated at compile time"
        } else {
            "this expression cannot be evaluated at compile time"
        };
        let (function, stopped) = place;
        self.report(
            Diagnostic::new(diagnostics::EVALUATION_FAILED, complaint)
                .label(self.current_declaration(), span, "")
                .label(function, stopped, message),
        );
    }

    fn report_runtime_constant_read(&mut self, declared: Span, span: Span) {
        let name = self.module().ast.file.slice(declared);
        let owner = self.current_declaration();
        self.report(
            Diagnostic::new(
                diagnostics::INVALID_OPERATION,
                "the value of a constant must be known at compile time",
            )
            .label(owner, span, "")
            .label(
                owner,
                declared,
                format!("`{name}` gets its value only when the program runs"),
            ),
        );
    }
}
