//! A function's constraints, after `where`: what its type parameters and
//! `const` values must satisfy. The declaration's own signature and a
//! materialized copy check its constraints. A known runtime signature in
//! a generic own check does not make a copy or check its constraints.

use arena::Id;
use arena::List;
use diagnostics::Diagnostic;
use mir::constant;
use model::semantic_types;
use model::thir;
use source::Span;
use tree::ast;

use crate::Checker;
use crate::base::builder;
use crate::generics::FunctionUse;

impl Checker<'_, '_> {
    /// Whether the constraints of `signature`, after `where`, hold for what
    /// is being checked, whose parameters are of the types `parameters`
    /// (`constraint_value`). Its `const` values are declared as in a body.
    /// In a function's own check, given nothing (`own_arguments`), one that
    /// names what no call gave is unknown and holds. One false is reported,
    /// for a copy at the call it was made for: each such call has the error.
    pub(crate) fn constraints_hold(
        &mut self,
        signature: ast::Signature,
        parameters: &[semantic_types::TypeId],
    ) -> bool {
        let constraints = signature.constraints;
        if constraints.is_empty() {
            return true;
        }
        let frame = self.frame();
        if frame.call.is_some() {
            return true;
        }
        let copy = frame.source;
        let known = !frame.is_generic_declaration();
        let original = frame.is_original();
        let module = copy.definition.module.index();
        let tree = &self.module().ast;
        let lists = &tree.children.lists;
        let first = lists.get(constraints, 0);
        let last = lists.get(constraints, constraints.len() - 1);
        let span = Span {
            start: tree.children.constraints.span(first).start,
            end: tree.children.constraints.span(last).end,
        };
        let mut body = thir::Body::default();
        let mut builder =
            builder::ThirBuilder::new(self, &mut body, builder::LeaveTarget::ConstantValue, span);
        builder.declare_parameters(signature, parameters);
        let mut holds = true;
        let mut false_constraints = Vec::new();
        for constraint in lists.items(constraints) {
            let before = builder.checker.tables.module_checks[module]
                .emitted_diagnostics()
                .len();
            match builder.constraint_value(constraint) {
                Some(true) => {}
                Some(false) => false_constraints.push(tree.children.constraints.span(constraint)),
                None if known => holds = false, // reported
                None => {
                    let diagnostics =
                        builder.checker.tables.module_checks[module].emitted_diagnostics();
                    holds &= !diagnostics[before..].iter().any(Diagnostic::is_error);
                }
            }
        }
        self.record_declaration_body(span, body);
        holds &= false_constraints.is_empty();
        // Each concrete use reports its own failed constraints (`use_copy`).
        if !original {
            let copied = self
                .tables
                .copies
                .get_mut(&copy)
                .expect("a concrete use started this copy");
            copied.false_constraints = false_constraints;
            return holds;
        }
        for span in false_constraints {
            let message = format!("`{}` is false", tree.file.slice(span));
            let diagnostic = Diagnostic::new(diagnostics::INVALID_OPERATION, message);
            self.report(diagnostic.label(self.current_declaration(), span, ""));
        }
        holds
    }
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// Whether `constraint`, after a function's `where`, holds: its subject,
    /// a type, implements the interface its bound names, or the function its
    /// bound names gives `true` when called at compile time with the subject
    /// first, then the constraint's arguments. `None` when that is not
    /// known: after an error, reported, or for an open subject
    /// (`Types::is_open`), which each copy decides.
    fn constraint_value(&mut self, constraint: Id<ast::Constraint>) -> Option<bool> {
        let tree = &self.checker.module().ast;
        let span = tree.children.constraints.span(constraint);
        let ast::Constraint {
            subject,
            bound,
            arguments,
        } = tree.children.constraints[constraint];
        let bound_span = tree.exprs.span(bound);
        let bound_text = tree.file.slice(bound_span);
        let inputs = std::iter::once(subject).chain(tree.children.lists.items(arguments));
        let resolved = match tree.exprs[bound] {
            ast::Expr::Path(path) => self.checker.resolve_value_path(path),
            _ => self.resolve(bound_span).map(|symbol| (symbol, None)),
        };
        let bound_type = match resolved {
            Some((symbol @ thir::Symbol::Function(_), written_owner)) => {
                let given: Vec<_> = inputs.collect();
                let checked = self.check_in_constant(|builder| {
                    let found = builder.function_called(Some(symbol), bound_span);
                    builder.call_found(
                        found,
                        None,
                        written_owner,
                        bound_span,
                        List::EMPTY,
                        &given,
                        span,
                    )
                });
                if checked.ty == semantic_types::TypeId::INVALID {
                    return None; // reported
                }
                if checked.ty != semantic_types::TypeId::BOOL {
                    let ty = self.checker.type_text(checked.ty);
                    let message =
                        format!("`{bound_text}` gives `{ty}`, but a constraint needs `bool`");
                    self.checker
                        .error(diagnostics::TYPE_MISMATCH, message, bound_span);
                    return None;
                }
                return match self.known_constant(checked, span)? {
                    semantic_types::CheckedConstant::Known(semantic_types::Constant {
                        value: constant::Value::Bool(holds),
                        ..
                    }) => Some(holds),
                    semantic_types::CheckedConstant::Known(_) => {
                        unreachable!("a `bool` constant is a `Value::Bool`")
                    }
                    // Each copy works it out.
                    semantic_types::CheckedConstant::PerCopy(_) => None,
                };
            }
            // A bound gives no type arguments, which a generic one needs;
            // without them, the rest is still resolved below.
            Some((thir::Symbol::Type(definition), _)) => Some(
                match (self.checker).written_type_arguments(
                    definition,
                    bound_text,
                    List::EMPTY,
                    bound_span,
                ) {
                    Some(_) => self.checker.declared_type(definition, bound_span),
                    None => semantic_types::TypeId::INVALID,
                },
            ),
            _ => None,
        };
        if let Some(interface) = bound_type.filter(|&ty| self.checker.is_interface(ty)) {
            if arguments.is_empty() {
                let ty = self.written_type_argument(subject);
                // Reported, or each copy knows it.
                if ty == semantic_types::TypeId::INVALID || self.checker.tables.types.is_open(ty) {
                    return None;
                }
                if self.checker.tables.types.members(ty).is_none() {
                    return Some(false);
                }
                // `None` after reporting what the type lacks.
                return self
                    .checker
                    .interface_conformance(ty, interface, span, FunctionUse::Concrete)
                    .map(|_| true);
            }
            let message = format!("`{bound_text}` is an interface, which takes no arguments");
            self.checker
                .error(diagnostics::WRONG_ARGUMENT_COUNT, message, span);
        } else if resolved.is_some() && bound_type != Some(semantic_types::TypeId::INVALID) {
            let message = format!("`{bound_text}` is not an interface or a function");
            self.checker
                .error(diagnostics::INVALID_OPERATION, message, bound_span);
        }
        for argument in inputs {
            self.resolve_constraint_argument(argument);
        }
        None
    }

    /// Without a usable bound, even `&x` could name a type or a value.
    fn resolve_constraint_argument(&mut self, mut argument: Id<ast::Expr>) {
        let tree = &self.checker.module().ast;
        while let ast::Expr::Parentheses(inner) | ast::Expr::Reference { value: inner, .. } =
            tree.exprs[argument]
        {
            argument = inner;
        }
        match tree.exprs[argument] {
            ast::Expr::Name => {
                self.resolve(tree.exprs.span(argument));
            }
            ast::Expr::Path(path) => {
                if let Some((_, _, types)) = self.checker.resolve_path(path) {
                    for ty in tree.children.lists.items(types) {
                        self.checker.resolve_type(ty);
                    }
                }
            }
            ast::Expr::Type(ty) => {
                self.checker.resolve_type(ty);
            }
            ast::Expr::Tuple(parts) => {
                for part in tree.children.lists.items(parts) {
                    // Tuples written in tuples are a deep recursion.
                    source::grow_stack(|| self.resolve_constraint_argument(part));
                }
            }
            // A value named `range` can itself be indexed.
            ast::Expr::Index { value, .. }
                if let name = tree.file.slice(tree.exprs.span(value))
                    && name == semantic_types::builtin::RANGE
                    && !self.innermost.contains_key(name)
                    && self.checker.resolve_global(name).is_none() =>
            {
                self.checker.expression_type(argument);
            }
            _ => {
                self.check_in_constant(|builder| builder.check_expr(argument, None));
            }
        }
    }
}
