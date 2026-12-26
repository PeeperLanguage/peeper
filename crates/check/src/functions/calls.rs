//! Checking calls: of a function, a method or an interface's method, and
//! their arguments.

use std::num;

use arena::Id;
use arena::List;
use diagnostics::Diagnostic;
use ids::ConstArguments;
use ids::DeclarationCopy;
use ids::DefId;
use model::Callee;
use model::editor_facts;
use model::entries::ParameterKind;
use model::semantic_types;
use model::thir;
use source::Span;
use tree::ast;

use crate::builder;
use crate::reporting;
use crate::scope;

impl builder::ThirBuilder<'_, '_, '_> {
    /// Without a known signature, even `&x` could be a value or a type.
    /// Resolve names now. The concrete call checks argument roles.
    pub(crate) fn unbound_argument(&mut self, mut argument: Id<ast::Expr>) -> thir::Expr {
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
                    source::grow_stack(|| self.unbound_argument(part));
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
            ast::Expr::Spread(value) => return self.check_expr(value, None),
            _ => return self.check_expr(argument, None),
        }
        thir::Expr::UNDECIDED
    }

    /// `callee(arguments)`, written at `span`; a pipe gives its value as the
    /// first of `arguments`. Only a module's function, by
    /// its name or its path, can be called, or with a dot, `x.name(arguments)`,
    /// a type's function or an interface reference's method, which gets `x`
    /// as its `self`. A `...` parameter takes all the arguments past the
    /// others (`check_variadic`). A function with `const` parameters is
    /// called as its copy for what is written in their places
    /// (`copy_called`).
    pub(crate) fn check_call(
        &mut self,
        callee: Id<ast::Expr>,
        type_arguments: List<ast::Type>,
        arguments: &[Id<ast::Expr>],
        span: Span,
    ) -> thir::Expr {
        let tree = &self.checker.module().ast;
        let callee_span = tree.exprs.span(callee);
        let mut receiver = None;
        let mut written_owner = None;
        let found = match tree.exprs[callee] {
            ast::Expr::Name => {
                let symbol = match self.resolve(callee_span) {
                    // Their errors were reported.
                    Some(thir::Symbol::Local(thir::Local::Constant(constant)))
                        if self.body.constants[constant].value.is_none() =>
                    {
                        None
                    }
                    Some(thir::Symbol::Local(thir::Local::Variable(variable)))
                        if self.body.variables[variable].ty == semantic_types::TypeId::INVALID =>
                    {
                        None
                    }
                    symbol => symbol,
                };
                self.function_called(symbol, callee_span)
            }
            ast::Expr::Path(path) => {
                let (symbol, given) = self.checker.resolve_value_path(path).unzip();
                written_owner = given.flatten();
                self.function_called(symbol, callee_span)
            }
            ast::Expr::Selector { value, field } => match self.method(value, field, callee_span) {
                Some(Some((place, callee, signature))) => {
                    receiver = Some(place);
                    Some((callee, signature))
                }
                // Each copy finds the function: the arguments are checked
                // for their own errors only.
                Some(None) => {
                    for ty in tree.children.lists.items(type_arguments) {
                        self.checker.resolve_type(ty);
                    }
                    for &argument in arguments {
                        self.unbound_argument(argument);
                    }
                    return thir::Expr::UNDECIDED;
                }
                None => None,
            },
            _ => {
                self.checker
                    .not_supported(callee_span, "calls of computed functions");
                None
            }
        };
        self.call_found(
            found,
            receiver,
            written_owner,
            callee_span,
            type_arguments,
            arguments,
            span,
        )
    }

    /// The call at `span` of `found`, the callee written at `callee_span`
    /// and its type, with `type_arguments` and the written `arguments`,
    /// after `receiver`'s for a method (`check_call`), or after
    /// `written_owner`, the type written before a path's function
    /// (`Box::<i32>::name`). `None` was reported.
    #[expect(clippy::too_many_arguments, reason = "each is one fact of the call")]
    pub(crate) fn call_found(
        &mut self,
        found: Option<(Callee, semantic_types::TypeId)>,
        receiver: Option<Id<thir::Expr>>,
        written_owner: Option<semantic_types::TypeId>,
        callee_span: Span,
        type_arguments: List<ast::Type>,
        arguments: &[Id<ast::Expr>],
        span: Span,
    ) -> thir::Expr {
        let tree = &self.checker.module().ast;
        let text = tree.file.slice(callee_span);
        // The written arguments come after the receiver's.
        let first = usize::from(receiver.is_some());
        // The written arguments checked to find a type parameter, by place.
        let mut checked_early = Vec::new();
        let mut folded_uses = Vec::new();
        let mut missing_type = None;
        let entry = match found {
            Some((Callee::Function(function), _)) => Some(model::program::entry(
                self.checker.modules,
                function.definition,
            )),
            _ => None,
        };
        let function = entry.map(|entry| entry.function());
        let mut type_arguments = type_arguments;
        if !type_arguments.is_empty()
            && found.is_some()
            && function.is_none_or(|f| f.type_positions.is_empty())
        {
            let message = format!("`{text}` takes no type arguments");
            self.checker
                .error(diagnostics::WRONG_ARGUMENT_COUNT, message, callee_span);
            type_arguments = List::EMPTY;
        }
        let (callee, signature, named) = match found {
            Some((Callee::Function(function), signature))
                if entry.is_some_and(|entry| !entry.copy_parameters.is_empty()) =>
            {
                // The type that gives the owner's type parameters.
                let owner_type = receiver
                    .map(|receiver| self.body.exprs[receiver].ty)
                    .or(written_owner);
                let (copy, ty, named) = self.copy_called(
                    function.definition,
                    signature,
                    type_arguments,
                    arguments,
                    first,
                    owner_type,
                    &mut missing_type,
                    &mut checked_early,
                    &mut folded_uses,
                    callee_span.end,
                    span,
                );
                (copy.map(Callee::Function), ty, named)
            }
            Some((callee, ty)) => (Some(callee), ty, None),
            None => (None, semantic_types::TypeId::INVALID, None),
        };
        let mut callee = callee.filter(|_| !self.checker.tables.types.signature_failed(signature));
        let semantic_types::Type::Function {
            parameters,
            result,
            variadic,
            ..
        } = named.unwrap_or_else(|| self.checker.tables.types[signature].clone())
        else {
            self.body.has_errors |= found.is_some();
            for (place, &argument) in arguments.iter().enumerate() {
                if checked_early.get(place).is_some_and(Option::is_some) {
                    continue;
                }
                let kind = function.and_then(|f| f.parameters.get(first + place));
                if matches!(kind, Some(ParameterKind::Type | ParameterKind::Constant)) {
                    // A copy that failed its constraints already checked its inputs.
                    if found.is_some_and(|(_, ty)| ty == semantic_types::TypeId::INVALID) {
                        if kind == Some(&ParameterKind::Type) {
                            self.written_type_argument(argument);
                        } else {
                            self.check_in_constant(|builder| builder.check_expr(argument, None));
                        }
                    }
                    continue;
                }
                let argument = match tree.exprs[argument] {
                    ast::Expr::Spread(values) => values,
                    _ => argument,
                };
                self.add_expr(argument, None); // for its own errors
            }
            return thir::Expr::INVALID;
        };
        if !self.in_unsafe && function.is_some_and(|f| f.unsafe_to_call()) {
            let message = format!("calling `{text}` is allowed only in `unsafe` code");
            self.checker
                .error(diagnostics::UNSAFE_OPERATION, message, callee_span);
        }
        let required = function.map_or(parameters.len(), |f| f.parameters.len())
            - usize::from(variadic)
            - first;
        let (fixed, rest) = arguments.split_at(required.min(arguments.len()));
        let count_error = match rest {
            [] if fixed.len() < required => Some((span, "")),
            [extra, ..] if !variadic => Some((tree.exprs.span(*extra), "unexpected argument")),
            _ => None,
        };
        if let Some((at, label)) = count_error {
            let message = reporting::argument_count_message(
                text,
                "argument",
                required,
                variadic,
                arguments.len(),
            );
            let error = Diagnostic::new(diagnostics::WRONG_ARGUMENT_COUNT, message);
            self.checker
                .report(error.label(self.checker.current_declaration(), at, label));
            callee = None;
        }
        let mut checked: Vec<num::NonZeroU32> = Vec::with_capacity(parameters.len());
        if let Some(place) = receiver {
            // `self` takes the value itself; `&self` and `&mut self` borrow it.
            let argument = match *self.checker.tables.types.identity(parameters[0]) {
                semantic_types::Type::Reference { mutable, .. }
                | semantic_types::Type::InterfaceReference { mutable, .. } => {
                    let span = self.body.exprs.span(place);
                    let borrowed = self.check_borrow(mutable, place);
                    self.body.add(borrowed, span)
                }
                _ => place,
            };
            checked.push(argument.into());
        }
        let recovering = callee.is_none();
        let mut pass = |builder: &mut Self, argument: Id<thir::Expr>| {
            if builder.body.exprs[argument].is_invalid() {
                callee = None;
            }
            builder.reborrow_in_place(argument);
            checked.push(argument.into());
        };
        let mut declared = function.map(|f| f.typed_parameters(&parameters).skip(first));
        let mut uses = folded_uses.into_iter().peekable();
        for (place, &argument) in fixed.iter().enumerate() {
            let parameter = if let Some(declared) = &mut declared {
                let (kind, ty) = declared.next().expect("a fixed argument has a parameter");
                if kind != ParameterKind::Value {
                    if let Some((_, effect)) = uses.next_if(|&(at, _)| at == place) {
                        pass(self, effect);
                    }
                    continue;
                }
                ty.expect("a value parameter has a type")
            } else {
                parameters[first + place]
            };
            let argument = if let Some(early) = checked_early.get_mut(place)
                && (early.is_some() || recovering)
            {
                let value = early
                    .take()
                    .unwrap_or_else(|| self.inferred_argument(argument, Some(parameter)));
                // A missing parameter type can itself make coercion fail.
                if value.is_invalid() {
                    missing_type = None;
                }
                let required = self.require(value, argument, parameter);
                self.body.add(required, tree.exprs.span(argument))
            } else {
                self.add_required(argument, parameter)
            };
            pass(self, argument);
        }
        if variadic {
            let parameter = *parameters
                .last()
                .expect("a variadic function ends in a slice");
            let slice = self.check_variadic(rest, parameter, span);
            pass(self, slice);
        } else {
            for &extra in rest {
                self.add_expr(extra, None); // for its own errors
            }
        }
        if let Some(message) = missing_type {
            self.checker
                .error(diagnostics::INVALID_OPERATION, message, span);
        }
        // Even a folded-away call must fail its enclosing constant or body.
        let Some(callee) = callee else {
            self.body.has_errors = true;
            return self.failed_expr(result, &checked);
        };
        if let Callee::Function(function) = callee
            && entry.is_some_and(|entry| entry.is_builtin())
            && !self.checker.tables.types.arguments_open(function.arguments)
        {
            return (self.checker.builtin_answer(function, span)).unwrap_or(thir::Expr::INVALID);
        }

        // An open call still evaluates its arguments, including runtime reads.
        thir::Expr {
            ty: result,
            kind: thir::ExprKind::Call {
                callee,
                signature,
                arguments: self.body.children.lists.add(&checked),
            },
        }
    }

    /// What the function `symbol`, called at `span`, is: its callee and
    /// type. `None` when it is not a function, reported, or when finding it
    /// reported an error.
    pub(crate) fn function_called(
        &mut self,
        symbol: Option<thir::Symbol>,
        span: Span,
    ) -> Option<(Callee, semantic_types::TypeId)> {
        match symbol {
            Some(thir::Symbol::Function(definition)) => {
                let ty = self.checker.declared_type(definition, span);
                let function = DeclarationCopy {
                    definition,
                    arguments: ConstArguments::NONE,
                };
                Some((Callee::Function(function), ty))
            }
            Some(_) => {
                let text = self.checker.module().ast.file.slice(span);
                let message = format!("`{text}` is not a function");
                self.checker.error(diagnostics::NOT_CALLABLE, message, span);
                None
            }
            None => None,
        }
    }

    /// The function `name` of the type `value` is or points to, or the
    /// method `name` of the interface or interface reference `value` is,
    /// called with a dot written at `span`: the place of the value, of the
    /// interface, or of what the interface reference views, which the call
    /// gives as `self`, the callee, and its type. An interface's own
    /// function (`fn Shape::name`) is found before its methods; a name
    /// cannot be both (`project`'s `module_names`). `None` when reported;
    /// `Some(None)` for a value of an open type (`Types::is_open`), whose
    /// function each copy finds.
    fn method(
        &mut self,
        value: Id<ast::Expr>,
        name: ast::Ident,
        span: Span,
    ) -> Option<Option<(Id<thir::Expr>, Callee, semantic_types::TypeId)>> {
        let value = self.add_member_owner(value, name);
        let ty = self.body.exprs[value].ty;
        let types = &self.checker.tables.types;
        let target = types.identity(ty).pointee();
        let interface = match types[ty] {
            semantic_types::Type::InterfaceReference { interface, .. } => Some(interface),
            semantic_types::Type::Interface { .. } => Some(ty),
            _ => None,
        };
        if let Some(interface) = interface
            && let Some(definition) = self.checker.functions_of(target.unwrap_or(ty))
            && let text = name.text(&self.checker.module().ast.file)
            && (self.checker)
                .name_in(definition.module, scope::Owner::Type(definition), text)
                .is_none()
        {
            return self.interface_method(value, interface, name).map(Some);
        }
        // Only a reference or pointer passes its target as the receiver.
        // A type defined over one has its own methods.
        let place = if target.is_some() {
            self.through_pointer(value, self.body.exprs.span(value))
        } else {
            value
        };
        let ty = self.body.exprs[place].ty;
        if self.checker.tables.types.identity(ty).is_decided_per_copy() {
            return Some(None);
        }
        let Some(definition) = self.checker.functions_of(ty) else {
            if ty != semantic_types::TypeId::INVALID {
                let message = format!("`{}` has no functions", self.checker.type_text(ty));
                self.checker
                    .error(diagnostics::INVALID_OPERATION, message, name.span);
            }
            return None;
        };
        let head = self.checker.type_text(ty);
        let symbol = (self.checker).member(
            definition.module,
            scope::Owner::Type(definition),
            &head,
            name.span,
        )?;
        let (callee, signature) = self.function_called(Some(symbol), span)?;
        let Callee::Function(function) = callee else {
            unreachable!("a type's member is a function")
        };
        self.takes_self(function.definition, span)
            .then_some(Some((place, callee, signature)))
    }

    /// The method `name` of `interface` that `value`, an interface or a
    /// reference to one, calls, as `method` gives it: its place in the
    /// interface's table. A method taking `self` whole is called only on an
    /// interface, which it takes.
    fn interface_method(
        &mut self,
        value: Id<thir::Expr>,
        interface: semantic_types::TypeId,
        name: ast::Ident,
    ) -> Option<(Id<thir::Expr>, Callee, semantic_types::TypeId)> {
        let modules = self.checker.modules;
        let text = name.text(&self.checker.module().ast.file);
        let (definition, methods) = self.checker.interface_methods(interface, name.span)?;
        let names = || {
            model::program::method_names(modules, definition)
                .expect("an interface declaration has methods")
        };
        let Some(slot) = names().position(|method| method == text) else {
            // Another module's private ones cannot be called from here.
            let elsewhere = definition.module != self.checker.current_module();
            let functions = (self.checker)
                .names_in(definition.module, scope::Owner::Type(definition))
                .map(|(function, _)| function)
                .filter(|function| !elsewhere || model::program::is_exported(function));
            let meant = scope::nearest(text, names(), functions);
            let head = self.checker.type_text(interface);
            let message = format!("unknown name `{text}` in interface `{head}`");
            self.checker
                .report_unknown(diagnostics::UNDEFINED_NAME, name.span, message, meant);
            return None;
        };
        let signature = methods[slot];
        let member = editor_facts::FactKind::Member {
            owner: definition,
            place: slot as u32,
        };
        self.checker.record(name.span, member);
        let semantic_types::Type::Function { parameters, .. } =
            &self.checker.tables.types[signature]
        else {
            unreachable!("a method's type is a function type")
        };
        let callee = Callee::Method(slot as u32);
        let semantic_types::Type::InterfaceReference { .. } =
            self.checker.tables.types[self.body.exprs[value].ty]
        else {
            return Some((value, callee, signature)); // an interface, the place itself
        };
        if !matches!(
            self.checker.tables.types[parameters[0]],
            semantic_types::Type::InterfaceReference { .. }
        ) {
            let head = self.checker.type_text(interface);
            let message =
                format!("`{text}` takes `self` whole, so it cannot be called through `&{head}`");
            self.checker
                .error(diagnostics::INVALID_OPERATION, message, name.span);
            return None;
        }
        let place = self.through_pointer(value, self.body.exprs.span(value));
        Some((place, callee, signature))
    }

    /// Whether the function `function`, called with a dot at `span`, takes
    /// `self` first; reported when it does not.
    fn takes_self(&mut self, function: DefId, span: Span) -> bool {
        let modules = self.checker.modules;
        if model::program::entry(modules, function)
            .function()
            .takes_self
        {
            return true;
        }
        let path = model::program::declared_path(modules, function);
        let name = model::program::declared_text(modules, function);
        let message = format!("`{name}` takes no `self`: call it as `{path}(...)`");
        self.checker
            .error(diagnostics::INVALID_OPERATION, message, span);
        false
    }
}
