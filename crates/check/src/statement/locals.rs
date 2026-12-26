//! Local variables declared by `let`, loops and patterns.

use arena::Id;
use diagnostics::Diagnostic;
use model::semantic_types;
use model::thir;
use tree::ast;

use crate::builder;

impl builder::ThirBuilder<'_, '_, '_> {
    /// `let mut name: ty = value;`. The variable is declared after its value is
    /// checked, so the value cannot use it, and is visible from
    /// `visible_from` (`thir::Variable::visible_from`).
    pub(super) fn check_let_statement(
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
        // A declaration without an initializer has no expression to flag.
        self.body.has_errors |= ty == semantic_types::TypeId::INVALID;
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
}
