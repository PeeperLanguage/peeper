//! Check expressions required to be constant and ask the session for their values.

use arena::Id;
use diagnostics::Diagnostic;
use eval::interpreter;
use ids::ConstArguments;
use ids::DeclarationCopy;
use model::entries;
use model::semantic_types;
use model::thir;
use source::Span;
use tree::ast;

use crate::Checker;
use crate::builder;
use crate::concepts::leaving;

/// A use can require several functions, such as the methods of one conversion.
pub(crate) enum FunctionUse<'a> {
    SignatureOnly,
    Concrete,
    Pending {
        calls: &'a mut Vec<DeferredCall>,
        start: usize,
    },
}

/// Preserve the written arguments for diagnostics even when copies are shared.
pub(crate) struct DeferredCall {
    pub(crate) copy: DeclarationCopy,
    pub(crate) pattern: semantic_types::TypeId,
    pub(crate) span: Span,
    pub(crate) written: ConstArguments,
    /// Skip the rest of a failed use, but check the next independent one.
    pub(crate) requires_previous: bool,
}

impl builder::Evaluation {
    /// An unused generic needs bodies only for values evaluated at compile time.
    pub(crate) fn function_use(&mut self, checker: &Checker<'_, '_>) -> FunctionUse<'_> {
        match self {
            Self::Pending(calls) => FunctionUse::Pending {
                start: calls.len(),
                calls,
            },
            Self::Runtime if checker.frame().is_generic_declaration() => FunctionUse::SignatureOnly,
            Self::Runtime | Self::Constant => FunctionUse::Concrete,
        }
    }
}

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
        self.known_constant(checked, span, "")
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

    /// If a later signature fails, none of this group's bodies will run.
    pub(crate) fn check_function_group<R>(
        &mut self,
        check: impl FnOnce(&mut Checker<'_, '_>, &mut FunctionUse<'_>) -> Option<R>,
    ) -> Option<R> {
        let mut usage = self.evaluation.function_use(self.checker);
        let checked = check(self.checker, &mut usage);
        if checked.is_none()
            && let FunctionUse::Pending { calls, start } = usage
        {
            calls.truncate(start);
        }
        checked
    }

    /// In a generic declaration, collect only the calls inside this operand.
    /// A nested constant checks its own calls immediately.
    pub(crate) fn check_before_demand<R>(
        &mut self,
        check: impl FnOnce(&mut Self) -> R,
    ) -> (R, Vec<DeferredCall>) {
        if matches!(
            self.evaluation.function_use(self.checker),
            FunctionUse::Concrete
        ) {
            return (check(self), Vec::new());
        }
        let outer = std::mem::replace(
            &mut self.evaluation,
            builder::Evaluation::Pending(Vec::new()),
        );
        let checked = check(self);
        let builder::Evaluation::Pending(found) = std::mem::replace(&mut self.evaluation, outer)
        else {
            unreachable!("nested evaluation restores its scope")
        };
        (checked, found)
    }

    /// An outer constant may still need calls that the inner expression didn't run.
    pub(crate) fn defer_calls(&mut self, calls: Vec<DeferredCall>) {
        if let builder::Evaluation::Pending(outer) = &mut self.evaluation {
            outer.extend(calls);
        }
    }

    /// Request bodies for the expression being evaluated. An enclosing
    /// operand may still have other pending calls, e.g. the array in
    /// `&make_array()[..limit()]` when only `limit()` supplies the length.
    pub(crate) fn finish_calls(&mut self, value: thir::Expr, span: Span) -> thir::Expr {
        let builder::Evaluation::Pending(pending) = &mut self.evaluation else {
            return value;
        };
        if pending.is_empty() {
            return value;
        }
        let mut calls = std::mem::take(pending);
        let needed = calls.extract_if(.., |call| {
            span.start <= call.span.start && call.span.end <= span.end
        });
        let value = self.require_calls(value, needed);
        self.defer_calls(calls);
        value
    }

    pub(crate) fn require_calls(
        &mut self,
        mut value: thir::Expr,
        calls: impl IntoIterator<Item = DeferredCall>,
    ) -> thir::Expr {
        // A failed constraint can leave a valid signature but no runnable body.
        self.check_for_evaluation(|builder| {
            let mut failed = false;
            for call in calls {
                if failed && call.requires_previous {
                    continue;
                }
                let signature =
                    builder
                        .checker
                        .copy_type(call.copy, call.pattern, call.span, call.written);
                failed = builder.checker.tables.types.signature_failed(signature);
                if failed {
                    value = thir::Expr::INVALID;
                }
            }
            value
        })
        .unwrap_or(thir::Expr::INVALID)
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
        reason: &str,
    ) -> Option<()> {
        for &variable in required {
            if self.body.variables[variable].ty != semantic_types::TypeId::INVALID {
                self.checker.report_runtime_constant_read(
                    self.body.variables.span(variable),
                    span,
                    reason,
                );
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
        reason: &str,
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
                self.check_constant_reads(&captures, span, reason)?;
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
        let definition = self.checker.current_declaration();
        let run = self
            .checker
            .evaluator
            .evaluate(
                self.checker.tables,
                definition,
                self.body,
                expression,
                &captures,
                &temporaries,
            )
            .unwrap_or_else(|failure| {
                self.checker
                    .report_const_failure(self.body, expression, &captures, failure, reason);
                None
            })?;
        let constant = known(run.value);
        let Some(&(first, ..)) = run.capture_uses.first() else {
            return Some((constant, None));
        };
        // A standalone constraint has no enclosing body to check these uses.
        if matches!(
            self.leave_targets[..],
            [builder::LeaveTarget::ConstantValue]
        ) {
            self.checker.report_runtime_constant_read(
                self.body.variables.span(captures[first]),
                span,
                reason,
            );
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
    /// Report a failed run at the demand and the operation that stopped it.
    fn report_const_failure(
        &mut self,
        body: &thir::Body,
        expression: Id<thir::Expr>,
        captures: &[Id<thir::Variable>],
        failure: interpreter::Failure,
        reason: &str,
    ) {
        let span = body.exprs.span(expression);
        let (place, message) = 'failed: {
            let (callee, place) = match failure {
                interpreter::Failure::RuntimeVariable { index } => {
                    self.report_runtime_constant_read(
                        body.variables.span(captures[index]),
                        span,
                        reason,
                    );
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
                .label(self.current_declaration(), span, reason)
                .label(function, stopped, message),
        );
    }

    fn report_runtime_constant_read(&mut self, declared: Span, span: Span, reason: &str) {
        let name = self.module().ast.file.slice(declared);
        let owner = self.current_declaration();
        self.report(
            Diagnostic::new(
                diagnostics::INVALID_OPERATION,
                "the value of a constant must be known at compile time",
            )
            .label(owner, span, reason)
            .label(
                owner,
                declared,
                format!("`{name}` gets its value only when the program runs"),
            ),
        );
    }
}
