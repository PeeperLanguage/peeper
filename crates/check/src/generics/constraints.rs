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
        let frame = (self.tables.stack.last()).expect("a declaration is being checked");
        let (arguments, copy) = (frame.arguments, frame.copy());
        let known = !self.in_own_check();
        let module = copy.definition.module.index();
        let tree = &self.module().ast;
        let constraints: Vec<Id<ast::Constraint>> =
            tree.children.lists.items(signature.constraints).collect();
        let last = *constraints.last().expect("the signature has constraints");
        let span = Span {
            start: tree.children.constraints.span(constraints[0]).start,
            end: tree.children.constraints.span(last).end,
        };
        let mut body = thir::Body::default();
        let outermost = builder::LeaveTarget::ConstantValue;
        let mut builder = builder::ThirBuilder::new(self, &mut body, outermost);
        let block = thir::Block {
            parent: None,
            statements: List::EMPTY,
            tail: None,
        };
        let scope = builder.body.add(block, span);
        builder.declare_parameters(signature, arguments, parameters, scope);
        let mut holds = true;
        let mut false_ones = Vec::new();
        for constraint in constraints {
            let reported = builder.checker.tables.module_checks[module].findings.len();
            match builder.constraint_value(constraint) {
                Some(true) => {}
                Some(false) => false_ones.push(constraint),
                None if known => holds = false, // reported
                None => {
                    let found = &builder.checker.tables.module_checks[module].findings[reported..];
                    holds &= !found.iter().any(|finding| finding.diagnostic.is_error());
                }
            }
        }
        self.record_declaration_body(span, body);
        let tree = &self.module().ast;
        let spans: Vec<Span> = (false_ones.iter())
            .map(|&constraint| tree.children.constraints.span(constraint))
            .collect();
        holds &= spans.is_empty();
        // A made copy's false constraint is each caller's error, reported at
        // each use (`use_copy`); a copy checked without being made is the
        // use's own check.
        if let Some(copied) = self.tables.copies.get_mut(&copy) {
            copied.false_constraints = spans;
            return holds;
        }
        for span in spans {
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
                    .interface_conformance(ty, interface, span, false)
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
