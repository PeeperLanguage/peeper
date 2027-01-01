//! Local variables declared by `let`, loops and patterns.

use arena::Id;
use diagnostics::Diagnostic;
use diagnostics::fix::Confidence;
use model::semantic_types;
use model::thir;
use model::thir::{BindingSite, Variable};
use source::Span;
use tree::ast;

use crate::core::builder;
use crate::core::builder::Binding;

impl builder::ThirBuilder<'_, '_, '_> {
    /// `let mut name: ty = value;`. The variable is declared after its value is
    /// checked, and becomes visible at the end of a complete statement.
    pub(super) fn check_let_statement(
        &mut self,
        mutable: bool,
        name: ast::Ident,
        ty: Option<Id<ast::Type>>,
        value: Option<Id<ast::Expr>>,
        statement: Option<Span>,
    ) -> thir::Stmt {
        let declared = ty.map(|written| {
            let ty = self.checker.resolve_value_type(written);
            if ty == semantic_types::TypeId::INVALID {
                self.checker.record_incomplete_binding(name.span, written);
            }
            ty
        });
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
        // A declaration without an initializer has no expression to flag.
        self.body.has_errors |= ty == semantic_types::TypeId::INVALID;
        let variable = self.add_named_variable(name, ty, mutable, initialized);
        if let Some(value) = value {
            self.body.keep_temporaries(value, variable);
        }
        let hidden = self.bind(
            thir::Local::Variable(variable),
            BindingSite::Block,
            statement.map(|span| span.end),
            None,
        );
        if let Some(thir::Local::Variable(outer)) = hidden
            && self.body.variables[outer].mutable
        {
            // Likely meant as `x = ...`: the outer local stays unchanged.
            let file = &self.checker.module().ast.file;
            let text = name.text(file);
            let owner = self.checker.current_declaration();
            let mut warning = Diagnostic::new(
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
            );
            if let Some(statement) = statement
                && declared.is_none()
                && ty != semantic_types::TypeId::INVALID
                && ty == self.body.variables[outer].ty
                && let prefix = (Span {
                    start: statement.start,
                    end: name.span.start,
                })
                && file.slice(prefix).trim_end() == "let"
            {
                let help =
                    format!("to change the outer `{text}`, write `{text} = ...` without `let`");
                warning = warning.fix(
                    help,
                    vec![self.checker.fix(prefix, String::new())],
                    Confidence::Manual,
                );
            }
            self.checker.report(warning);
        }
        thir::Stmt::Let { variable, value }
    }

    /// Loops and patterns evaluate the source once. Keep anything it
    /// borrows alive for as long as the hidden binding.
    pub(crate) fn hold_in_block(
        &mut self,
        value: Id<thir::Expr>,
    ) -> (Id<thir::Stmt>, Id<thir::Expr>) {
        let span = self.body.exprs.span(value);
        let ty = self.body.exprs[value].ty;
        let variable = self.add_hidden_variable(ty, false, span);
        self.body.keep_temporaries(value, variable);
        let set = thir::Stmt::Let {
            variable,
            value: Some(value),
        };
        let read = thir::Expr {
            ty,
            kind: thir::ExprKind::Variable(variable),
        };
        (self.body.add(set, span), self.body.add(read, span))
    }

    /// The variable `name` of the current block, visible from
    /// `visible_from`, which a statement the checker writes there sets: a
    /// loop's variable, set each pass, or a name a pattern gives.
    pub(crate) fn declare_block_variable(
        &mut self,
        ty: semantic_types::TypeId,
        name: ast::Ident,
        binding: Binding,
        visible_from: u32,
    ) -> Id<Variable> {
        let (mutable, read_only_kind) = match binding {
            Binding::Declared { mutable } => (mutable, None),
            Binding::ReadOnly(kind) => (false, Some(kind)),
        };
        let variable = self.add_named_variable(name, ty, mutable, true);
        self.bind(
            thir::Local::Variable(variable),
            BindingSite::Block,
            Some(visible_from),
            read_only_kind,
        );
        variable
    }
}
