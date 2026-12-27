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
use model::semantic_types::Type;
use model::semantic_types::TypeId;
use model::thir;
use source::Span;
use tree::ast;

use crate::Checker;
use crate::builder;
use crate::expression::expected::Expected;
use crate::expression::expected::PartialType;
use crate::functions::missing_arguments::ShortCall;
use crate::reporting;
use crate::scope;
use crate::stack::Frame;

/// An argument with no position yet may still fit both a runtime parameter
/// and a constant. Decide its scope before checking its operands.
pub(crate) enum Target<'a> {
    Known(Expected<'a>),
    Unplaced {
        slots: &'a [(ParameterKind, Option<TypeId>)],
        /// A type established without relying on the caller's control flow.
        /// It can locate even an argument whose evaluation failed.
        independent_type: &'a mut Option<TypeId>,
    },
}

impl<'a> From<Expected<'a>> for Target<'a> {
    fn from(hint: Expected<'a>) -> Self {
        Self::Known(hint)
    }
}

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
            ast::Expr::Name { .. } => {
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
        context: Target<'_>,
    ) -> thir::Expr {
        let tree = &self.checker.module().ast;
        let callee_span = tree.exprs.span(callee);
        let mut receiver = None;
        let mut written_owner = None;
        let found = match tree.exprs[callee] {
            ast::Expr::Name { .. } => {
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
        self.check_operands(
            context,
            |checker, ty| {
                // A receiver was already checked in the surrounding scope.
                let Some((_, signature)) = found else {
                    return false;
                };
                let Type::Function { result, .. } = checker.tables.types[signature] else {
                    return false;
                };
                receiver.is_none() && PartialType::Typed(result).fits(checker, ty)
            },
            |builder| {
                builder.call_found(
                    found,
                    receiver,
                    written_owner,
                    callee_span,
                    type_arguments,
                    arguments,
                    span,
                )
            },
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
        found: Option<(Callee, TypeId)>,
        receiver: Option<Id<thir::Expr>>,
        written_owner: Option<TypeId>,
        callee_span: Span,
        mut type_arguments: List<ast::Type>,
        arguments: &[Id<ast::Expr>],
        span: Span,
    ) -> thir::Expr {
        let Some((target, pattern)) = found else {
            return self.recover_call(arguments, &[], &[], TypeId::INVALID);
        };
        let tree = &self.checker.module().ast;
        let text = tree.file.slice(callee_span);
        let first = usize::from(receiver.is_some());
        let declaration = match target {
            Callee::Function(copy) => {
                let entry = model::program::entry(self.checker.modules, copy.definition);
                Some((copy.definition, entry))
            }
            Callee::Method(_) => None,
        };
        let function = declaration.map(|(_, entry)| entry.function());
        if !type_arguments.is_empty() && function.is_none_or(|f| f.type_positions.is_empty()) {
            let message = format!("`{text}` takes no type arguments");
            self.checker
                .error(diagnostics::WRONG_ARGUMENT_COUNT, message, callee_span);
            type_arguments = List::EMPTY;
        }

        let (required, variadic) = match &self.checker.tables.types[pattern] {
            Type::Function {
                parameters,
                variadic,
                ..
            } => {
                let count = function.map_or(parameters.len(), |f| f.parameters.len());
                (count - usize::from(*variadic) - first, *variadic)
            }
            _ => (arguments.len(), false), // recover_call checks each argument
        };
        let (mut fixed, mut rest) = arguments.split_at(required.min(arguments.len()));
        let short = fixed.len() < required;
        // A spread cannot bind a positional type, even when earlier arguments are missing.
        if short
            && variadic
            && let Some(at) = fixed
                .iter()
                .position(|&id| matches!(tree.exprs[id], ast::Expr::Spread(_)))
        {
            fixed = &fixed[..at];
        }
        let mut checked_early = Vec::new();
        let mut folded_uses = Vec::new();
        let mut missing_type = None;
        let (callee, signature, named) = if let Some(generic) =
            declaration.filter(|(_, entry)| !entry.copy_parameters.is_empty())
        {
            let owner_type = receiver
                .map(|receiver| self.body.exprs[receiver].ty)
                .or(written_owner);
            let (copy, ty, named) = self.copy_called(
                generic,
                pattern,
                type_arguments,
                fixed,
                first,
                short,
                owner_type,
                &mut missing_type,
                &mut checked_early,
                &mut folded_uses,
                callee_span.end,
                span,
            );
            (copy.map(Callee::Function), ty, named)
        } else {
            (Some(target), pattern, None)
        };
        let Type::Function {
            parameters, result, ..
        } = named.unwrap_or_else(|| self.checker.tables.types[signature].clone())
        else {
            self.body.has_errors = true;
            let kinds = function.map_or(&[][..], |f| &f.parameters[first..]);
            return self.recover_call(arguments, kinds, &checked_early, pattern);
        };
        let mut callee = callee.filter(|_| !self.checker.tables.types.signature_failed(signature));
        if !self.in_unsafe && function.is_some_and(|f| f.unsafe_to_call()) {
            let message = format!("calling `{text}` is allowed only in `unsafe` code");
            self.checker
                .error(diagnostics::UNSAFE_OPERATION, message, callee_span);
        }
        // Only a diagnostic needs to trace a method slot back to its interface.
        let source = |types: &semantic_types::Types| match target {
            Callee::Function(copy) => (copy.definition, None),
            Callee::Method(slot) => {
                let interface = types[parameters[0]].pointee().unwrap_or(parameters[0]);
                let owner = types[interface]
                    .definition()
                    .expect("an interface has a declaration");
                (owner, Some(slot))
            }
        };
        let count_error = || {
            reporting::argument_count_message(text, "argument", required, variadic, arguments.len())
        };
        if !variadic && let Some(&extra) = rest.first() {
            self.report_argument_count(
                count_error(),
                tree.exprs.span(extra),
                "unexpected argument",
                source(&self.checker.tables.types),
            );
            callee = None;
        }

        let mut checked: Vec<num::NonZeroU32> = Vec::with_capacity(parameters.len());
        if let Some(place) = receiver {
            let argument = self.check_receiver(place, parameters[0]);
            checked.push(argument.into());
        }
        let mut declared = function.map(|f| f.typed_parameters(&parameters).skip(first));
        let mut parameter = |place| match &mut declared {
            Some(slots) => slots.next().expect("a fixed argument has a parameter"),
            None => (ParameterKind::Value, Some(parameters[first + place])),
        };
        let tail = variadic.then(|| {
            *parameters
                .last()
                .expect("a variadic function ends in a slice")
        });
        let recovered = if short {
            let mut slots: Vec<_> = (0..required).map(&mut parameter).collect();
            if let Some(slice) = tail {
                slots.push((ParameterKind::Variadic, Some(self.variadic_element(slice))));
            }
            let call = ShortCall {
                arguments,
                source: source(&self.checker.tables.types),
                parameters: slots,
                receiver: first,
                callee: callee_span,
                span,
            };
            let given = self.place_arguments(
                &call,
                required,
                fixed.len(),
                &mut checked_early,
                count_error(),
            );
            (fixed, rest) = arguments.split_at(given.len());
            callee = None;
            Some((call, given))
        } else {
            None
        };
        let recovering = callee.is_none() && !short;
        let mut pass = |builder: &mut Self, argument: Id<thir::Expr>| {
            if builder.body.exprs[argument].is_invalid() {
                callee = None;
            }
            builder.reborrow_in_place(argument);
            checked.push(argument.into());
        };
        let mut uses = folded_uses.into_iter().peekable();
        // Several arguments may fit the same long run of parameters.
        // Retain the alternatives only while checking one argument.
        let mut choices = Vec::new();
        for (place, &argument) in fixed.iter().enumerate() {
            let (kind, hint, position) = if let Some((call, given)) = &recovered {
                call.target(self.checker, place, given, &mut choices)
            } else {
                let (kind, ty) = parameter(place);
                (kind, ty.into(), Some(first + place))
            };
            if kind == ParameterKind::Type || (!short && kind == ParameterKind::Constant) {
                if let Some((_, effect)) = uses.next_if(|&(at, _)| at == place) {
                    pass(self, effect);
                }
                continue;
            }
            let early = if let Some(early) = checked_early.get_mut(place)
                && (early.is_some() || recovering)
            {
                let value = early
                    .take()
                    .unwrap_or_else(|| self.inferred_argument(argument, hint));
                if value.is_invalid() {
                    missing_type = None;
                }
                Some(value)
            } else {
                None
            };
            if kind == ParameterKind::Constant {
                let (definition, _) = source(&self.checker.tables.types);
                if let Some((_, Some(uses))) =
                    self.const_call_argument(definition, position, argument, hint, early)
                {
                    pass(self, uses);
                }
                continue;
            }
            let value = match hint {
                Expected::Exact(ty) if !short || ty != TypeId::INVALID => {
                    self.check_argument(argument, early, ty, source, position)
                }
                _ => early.unwrap_or_else(|| self.inferred_argument(argument, hint)),
            };
            let id = self.body.add(value, tree.exprs.span(argument));
            pass(self, id);
        }
        if let Some(mut parameter) = tail {
            if short && self.checker.tables.types.is_open(parameter) {
                parameter = TypeId::INVALID;
            }
            let values = rest.iter().enumerate().map(|(i, &id)| {
                (
                    id,
                    checked_early
                        .get_mut(fixed.len() + i)
                        .and_then(Option::take),
                )
            });
            let slice = self
                .check_variadic(values, parameter, span)
                .unwrap_or_else(|| self.body.add(thir::Expr::INVALID, span));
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
            && declaration.is_some_and(|(_, entry)| entry.is_builtin())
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

    fn variadic_element(&self, parameter: TypeId) -> TypeId {
        self.checker.tables.types[parameter]
            .elements()
            .map_or(TypeId::INVALID, |(element, _)| element)
    }

    /// A lone slice or reference can be lent directly. Otherwise borrow a
    /// temporary array, so writes through `...mut T` affect its elements only.
    fn check_variadic(
        &mut self,
        values: impl ExactSizeIterator<Item = (Id<ast::Expr>, Option<thir::Expr>)>,
        parameter: TypeId,
        span: Span,
    ) -> Option<Id<thir::Expr>> {
        let tree = &self.checker.module().ast;
        let element = self.variadic_element(parameter);
        let mut values = values.peekable();
        let alone = (values.len() == 1).then_some(parameter);
        let array = if alone.is_some()
            && let Some(&(only, _)) = values.peek()
            && let ast::Expr::Spread(operand) = tree.exprs[only]
        {
            let written = tree.unparenthesized(operand);
            let spread = self.add_spread(written, Some(element), false);
            if matches!(
                self.checker.tables.types[self.body.exprs[spread].ty],
                Type::Slice { .. } | Type::Reference { .. }
            ) {
                let slice = self.body.exprs[spread].clone();
                self.body.exprs[spread] = self.require(slice, written, parameter);
                return Some(spread);
            }
            let (part, count) =
                self.count_spread(spread, &mut Some(element), tree.exprs.span(written), false)?;
            if let Some((at, reason)) = count.later {
                self.checker.error(diagnostics::TYPE_MISMATCH, reason, at);
                return None;
            }
            self.array_from_entries(&[part.into()], element, None, Some(count), span)
        } else {
            let (parts, count, _) = self.check_entries(values, Some(element), alone, false);
            if element != TypeId::INVALID
                && let Some((spread, reason)) = count.and_then(|count| count.later)
            {
                let message = format!(
                    "{reason}, so a call cannot build an array around it; pass a slice as the \
                     only argument for `...`"
                );
                self.checker
                    .error(diagnostics::TYPE_MISMATCH, message, spread);
                return None;
            }
            self.array_from_entries(&parts, element, None, count, span)
        }?;
        let place = self.body.add(array, span);
        let slice = self.borrow_as(parameter, place);
        Some(self.body.add(slice, span))
    }

    /// Without a signature, still check arguments for independent errors.
    fn recover_call(
        &mut self,
        arguments: &[Id<ast::Expr>],
        kinds: &[ParameterKind],
        checked_early: &[Option<thir::Expr>],
        pattern: TypeId,
    ) -> thir::Expr {
        let tree = &self.checker.module().ast;
        // A copy that failed its constraints already checked its type and constant inputs.
        let inputs_checked = pattern != TypeId::INVALID;
        for (place, &argument) in arguments.iter().enumerate() {
            if checked_early.get(place).is_some_and(Option::is_some) {
                continue;
            }
            match kinds.get(place) {
                Some(ParameterKind::Type | ParameterKind::Constant) if inputs_checked => {}
                Some(ParameterKind::Type) => {
                    self.written_type_argument(argument);
                }
                Some(ParameterKind::Constant) => {
                    self.check_in_constant(|builder| builder.check_expr(argument, None));
                }
                Some(ParameterKind::Value | ParameterKind::Variadic) | None => {
                    let value = match tree.exprs[argument] {
                        ast::Expr::Spread(values) => values,
                        _ => argument,
                    };
                    self.add_expr(value, None);
                }
            }
        }
        thir::Expr::INVALID
    }

    /// Label a parameter only if the argument belongs to that one position.
    pub(crate) fn check_argument(
        &mut self,
        argument: Id<ast::Expr>,
        checked: Option<thir::Expr>,
        ty: TypeId,
        source: impl FnOnce(&semantic_types::Types) -> (DefId, Option<u32>),
        position: Option<usize>,
    ) -> thir::Expr {
        let value = checked.unwrap_or_else(|| self.check_expr(argument, Some(ty)));
        let mut error = match self.try_require(value, argument, ty) {
            Ok(value) => return value,
            Err(error) => error,
        };
        if let Some(position) = position {
            let (owner, method) = source(&self.checker.tables.types);
            let at = self.checker.parameter_span(owner, method, position);
            error = error.label(owner, at, "parameter declared here");
        }
        self.checker.report(error);
        thir::Expr::INVALID
    }

    pub(super) fn report_argument_count(
        &mut self,
        message: String,
        at: Span,
        label: &str,
        (owner, method): (DefId, Option<u32>),
    ) {
        let entry = model::program::entry(self.checker.modules, owner);
        let name = match method {
            None => entry.name,
            Some(slot) => entry.members()[slot as usize],
        };
        let caller = self.checker.current_declaration();
        let error = Diagnostic::new(diagnostics::WRONG_ARGUMENT_COUNT, message)
            .label(caller, at, label)
            .label(owner, name.span, "declared here");
        self.checker.report(error);
    }

    /// `self` takes the value itself. `&self` and `&mut self` borrow it.
    fn check_receiver(&mut self, place: Id<thir::Expr>, parameter: TypeId) -> Id<thir::Expr> {
        match *self.checker.tables.types.identity(parameter) {
            Type::Reference { mutable, .. } | Type::InterfaceReference { mutable, .. } => {
                let span = self.body.exprs.span(place);
                let borrowed = self.check_borrow(mutable, place);
                self.body.add(borrowed, span)
            }
            _ => place,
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

impl Checker<'_, '_> {
    /// Read the written signature in its module. Positions include `self`
    /// and type parameters passed in parentheses.
    pub(super) fn parameter_span(
        &mut self,
        owner: DefId,
        method: Option<u32>,
        position: usize,
    ) -> Span {
        let frame = Frame {
            source: DeclarationCopy {
                definition: owner,
                arguments: ConstArguments::NONE,
            },
            ..*self.frame()
        };
        self.in_frame(frame, |checker| {
            let tree = &checker.module().ast;
            let function = match method {
                None => checker.function_declaration(owner),
                Some(slot) => {
                    let ast::Decl::Type(interface) = checker.declaration(owner) else {
                        unreachable!("a method slot belongs to an interface")
                    };
                    let ast::Type::Interface { methods } = tree.types[interface.ty] else {
                        unreachable!("an interface declaration has methods")
                    };
                    let id = tree.children.lists.get(methods, slot as usize);
                    let ast::Decl::Function(function) = &tree.decls[id] else {
                        unreachable!("an interface method has a function signature")
                    };
                    function
                }
            };
            let parameter = tree
                .children
                .lists
                .get(function.signature.parameters, position);
            tree.children.params.span(parameter)
        })
    }
}
