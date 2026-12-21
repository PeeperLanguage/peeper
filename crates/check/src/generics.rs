//! Type and `const` parameters: finding the types a copy is made for, from
//! what is written or from a call's arguments; the copies themselves
//! (`copies`) and the constraints after `where` (`constraints`).

mod constraints;
pub(crate) mod copies;
mod editor;
pub(crate) mod uses;

use arena::Id;
use arena::List;
use ids::DeclarationCopy;
use ids::DefId;
use mir::constant;
use model::entries;
use model::semantic_types;
use model::thir;
use source::Span;
use tree::ast;

use crate::Checker;
use crate::base::builder;
use copies::SignatureCheck;

/// What a call or an interface conversion needs from a closed function.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum FunctionUse {
    SignatureOnly,
    Concrete,
}

impl Checker<'_, '_> {
    /// The value type the argument `argument` is read as where a parameter
    /// takes a type: a type the parser read (`ast::Expr::Type`), or a value
    /// spelled like a type, a name, a path, `&x`, `&mut x` or `range[x]`.
    /// Anything else is reported as not a type.
    pub(crate) fn resolve_type_argument(
        &mut self,
        argument: Id<ast::Expr>,
    ) -> semantic_types::TypeId {
        let resolved = self.expression_type(argument);
        let span = self.module().ast.exprs.span(argument);
        let resolved = self.type_argument(resolved, span);
        self.value_type_at(resolved, span)
    }

    /// `ty`, a type argument written or found at `span`, when a copy can be
    /// made for it; an owned interface is reported.
    pub(crate) fn type_argument(
        &mut self,
        ty: semantic_types::TypeId,
        span: Span,
    ) -> semantic_types::TypeId {
        if self.is_interface(ty) {
            return self.not_supported(span, "owned interfaces as type arguments");
        }
        ty
    }

    /// The receiver or written owner supplies its own already-bound types.
    fn find_owner_arguments(
        &self,
        owner_type: Option<semantic_types::TypeId>,
        found: &mut [Option<semantic_types::TypeId>],
    ) {
        if let Some(owner_type) = owner_type
            && !found.is_empty()
        {
            let arguments = self.tables.types[self.tables.types.real(owner_type)].arguments();
            for (found, given) in found.iter_mut().zip(self.tables.types.arguments(arguments)) {
                if let semantic_types::ConstArgument::Type(ty) = *given {
                    *found = Some(ty);
                }
            }
        }
    }
}

/// Written value arguments a call can use for inference. Variadic arguments
/// are checked separately and don't participate.
fn inference_inputs<'a>(
    function: &'a entries::FunctionEntry,
    types: &'a [semantic_types::TypeId],
    first: usize,
) -> impl Iterator<Item = (usize, entries::ParameterKind, semantic_types::TypeId)> + 'a {
    function
        .typed_parameters(types)
        .skip(first)
        .enumerate()
        .filter_map(|(place, (kind, ty))| {
            let ty = ty?;
            (kind != entries::ParameterKind::Variadic).then_some((place, kind, ty))
        })
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// A generic body checked on its own is never lowered. Only uses
    /// evaluated at compile time need a function copy during that check.
    pub(crate) fn function_use(&self) -> FunctionUse {
        if !self.in_constant && self.checker.frame().is_generic_declaration() {
            FunctionUse::SignatureOnly
        } else {
            FunctionUse::Concrete
        }
    }

    /// The type `argument`, written in the body for a type (a `const T:
    /// type` argument, a constraint's subject), names. A local of its name
    /// is a value, reported; a type of its name elsewhere is still the type.
    pub(crate) fn written_type_argument(
        &mut self,
        argument: Id<ast::Expr>,
    ) -> semantic_types::TypeId {
        let tree = &self.checker.module().ast;
        let written = tree.exprs.span(argument);
        if let ast::Expr::Name = tree.exprs[argument]
            && let name = tree.file.slice(written)
            && let Some(&position) = self.innermost.get(name)
            && self.checker.resolve_global(name).is_none()
        {
            let local = thir::Symbol::Local(self.names[position].local);
            return self
                .checker
                .type_named_by(local, written, List::EMPTY, written);
        }
        self.checker.resolve_type_argument(argument)
    }

    /// The copy of the function `definition` that its call at `span` with
    /// the written `arguments`, after `first` of the receiver, asks for,
    /// and its type. `owner_type`, the receiver's or the type written before
    /// the function (`Box::<i32>::name`), gives the owner's parameters.
    /// Each `const` argument is what the copy is made for: a type for
    /// `const T: type` (`resolve_type_argument`), else a value of the
    /// parameter's type known when compiling. A type parameter, `<T>`,
    /// takes no argument: its type is written at the call, in
    /// `type_arguments`, or found from the arguments of the parameters
    /// whose types name it, each matched against its parameter's type in the
    /// function's own type (`Types::find_parameters`), checked here, once,
    /// until every type parameter is found, and left in `checked_early` at
    /// its place for `check_call` to take. A missing or failed input gives
    /// no copy, but the caller can still check the types it knows.
    #[expect(clippy::too_many_arguments, reason = "each is one fact of the call")]
    pub(crate) fn copy_called(
        &mut self,
        definition: DefId,
        pattern: semantic_types::TypeId,
        type_arguments: List<ast::Type>,
        arguments: &[Id<ast::Expr>],
        first: usize,
        owner_type: Option<semantic_types::TypeId>,
        missing_type: &mut Option<String>,
        checked_early: &mut Vec<Option<thir::Expr>>,
        span: Span,
    ) -> (Option<DeclarationCopy>, semantic_types::TypeId) {
        let modules = self.checker.modules;
        let entry = model::program::entry(modules, definition);
        let function_entry = entry.function();
        let written_parameters = &function_entry.parameters[first..];
        let semantic_types::Type::Function {
            parameters,
            variadic,
            ..
        } = &self.checker.tables.types[pattern]
        else {
            return (None, pattern);
        };
        // A short call still checks the supplied arguments. The caller reports the count.
        let required = written_parameters.len() - usize::from(*variadic);
        let parameters = parameters.clone();
        // Its type parameters, its owner's (`fn Box<T>::name`) then its own (`<T>`),
        // which take no argument of their own. The receiver gives its
        // type's; the types written at the call, or else those found from
        // the arguments, give the rest.
        let owner_count = function_entry.owner_parameters;
        let type_parameters = owner_count + function_entry.type_parameters;
        let mut failed = arguments.len() < required;
        let mut types_found = vec![None; type_parameters];
        self.checker
            .find_owner_arguments(owner_type, &mut types_found[..owner_count]);
        if !type_arguments.is_empty() {
            let own = &mut types_found[owner_count..];
            if type_arguments.len() == own.len() {
                let written_types = self
                    .checker
                    .module()
                    .ast
                    .children
                    .lists
                    .items(type_arguments);
                for (found, written) in own.iter_mut().zip(written_types) {
                    *found = Some(self.checker.resolve_value_type(written));
                }
            } else {
                let function = model::program::declared_path(modules, definition);
                let message = crate::base::reporting::argument_count_message(
                    &function,
                    "type argument",
                    own.len(),
                    false,
                    type_arguments.len(),
                );
                self.checker
                    .error(diagnostics::WRONG_ARGUMENT_COUNT, message, span);
                failed = true;
            }
        } else if !types_found.is_empty() {
            failed |= self.infer_type_arguments(
                definition,
                arguments,
                inference_inputs(function_entry, &parameters, first)
                    .take_while(|&(place, ..)| place < arguments.len()),
                &mut types_found,
                checked_early,
            );
        }
        // Keep each place even after an error. A missing type cannot supply
        // an expectation to a later parameter.
        let mut given = vec![
            semantic_types::ConstArgument::Type(semantic_types::TypeId::INVALID);
            entry.copy_parameters.len()
        ];
        for (index, found) in types_found.into_iter().enumerate() {
            if let Some(ty) = found {
                let ty = self.checker.type_argument(ty, span);
                failed |= ty == semantic_types::TypeId::INVALID;
                given[index] = semantic_types::ConstArgument::Type(ty);
            } else if !failed {
                // One no parameter's type names, only the call can give.
                let function = model::program::declared_path(modules, definition);
                let file = &modules[definition.module.index()].ast.file;
                let name =
                    file.slice(entry.copy_parameters[index].expect("a type parameter is named"));
                let types = &self.checker.tables.types;
                let named = parameters[first..]
                    .iter()
                    .any(|&ty| types.parameters_named(ty, definition, type_parameters)[index]);
                // The owner's parameters are written after its name.
                let hint = match function.rsplit_once("::") {
                    _ if named => String::new(),
                    Some((owner, name)) if index < owner_count => {
                        format!(": write it at the call, `{owner}::<...>::{name}(...)`")
                    }
                    _ => format!(": write it at the call, `{function}::<...>(...)`"),
                };
                // An argument's own error takes precedence over missing inference.
                *missing_type = Some(format!(
                    "the arguments of `{function}` do not say what its `{name}` is{hint}"
                ));
                failed = true;
            }
        }
        let constants = function_entry
            .typed_parameters(&parameters)
            .skip(first)
            .take(arguments.len())
            .enumerate()
            .filter(|(_, (kind, _))| {
                matches!(
                    kind,
                    entries::ParameterKind::Type | entries::ParameterKind::Constant
                )
            });
        for (index, (place, (kind, ty))) in (type_parameters..).zip(constants) {
            let argument = arguments[place];
            if kind == entries::ParameterKind::Type {
                let ty = self.written_type_argument(argument);
                failed |= ty == semantic_types::TypeId::INVALID;
                given[index] =
                    semantic_types::ConstArgument::Type(self.checker.tables.types.real(ty));
                continue;
            }
            let mut ty = ty.expect("a `const` value has a type");
            if self.checker.tables.types.is_open(ty) {
                // Its type can name only parameters before it (`signature_type`).
                let prefix = DeclarationCopy {
                    definition,
                    arguments: self.checker.tables.types.const_arguments(&given),
                };
                ty = self.checker.in_call_signature(
                    prefix,
                    span,
                    SignatureCheck::Constant(first + place),
                );
            }
            let value = self.const_call_argument(
                argument,
                ty,
                checked_early.get_mut(place).and_then(Option::take),
            );
            // One each copy gives makes the arguments open: no copy is made.
            if let Some(constant) = value {
                given[index] = semantic_types::ConstArgument::Value(constant);
            } else {
                failed = true; // reported
            }
        }
        if failed && !self.checker.tables.types.is_open(pattern) {
            return (None, pattern);
        }
        let copy = DeclarationCopy {
            definition,
            arguments: self.checker.tables.types.const_arguments(&given),
        };
        if failed {
            let ty = self
                .checker
                .in_call_signature(copy, span, SignatureCheck::Project(pattern));
            return (None, ty);
        }
        let ty = self
            .checker
            .function_type_given(copy, pattern, span, self.function_use());
        (Some(copy), ty)
    }

    /// Infer missing type arguments by checking only the written arguments
    /// whose parameter's type names one still missing. Retain those
    /// expressions for the rest of the call; the others are checked as the
    /// copy's parameters, so they take the found types: `Max(small, 1)`,
    /// `F(1, none, true)` for `fn F<T, U>(x: T, y: ?T, z: U)`. An error
    /// finding `U` still leaves `none` with the type `?i32`.
    fn infer_type_arguments(
        &mut self,
        definition: DefId,
        arguments: &[Id<ast::Expr>],
        parameters: impl Iterator<Item = (usize, entries::ParameterKind, semantic_types::TypeId)>,
        types_found: &mut [Option<semantic_types::TypeId>],
        checked_early: &mut Vec<Option<thir::Expr>>,
    ) -> bool {
        checked_early.resize(arguments.len(), None);
        let mut failed = false;
        for (place, kind, ty) in parameters {
            if types_found.iter().all(Option::is_some) {
                break;
            }
            let named =
                self.checker
                    .tables
                    .types
                    .parameters_named(ty, definition, types_found.len());
            if !named
                .into_iter()
                .zip(types_found.iter())
                .any(|(named, found)| named && found.is_none())
            {
                continue;
            }
            // A failed constant can still give a type before evaluation rejects it.
            let mut infer = |builder: &mut Self| {
                let checked = builder.inferred_argument(arguments[place], None);
                if checked.ty != semantic_types::TypeId::INVALID {
                    builder.checker.tables.types.find_parameters(
                        ty,
                        checked.ty,
                        definition,
                        types_found,
                    );
                }
                checked
            };
            let checked = if kind == entries::ParameterKind::Constant {
                self.check_in_constant(infer)
            } else {
                infer(self)
            };
            failed |= checked.is_invalid();
            checked_early[place] = Some(checked);
        }
        failed
    }

    /// An argument in a call being inferred. A `void` expression can
    /// neither supply a type nor be passed to the recovered parameter.
    pub(crate) fn inferred_argument(
        &mut self,
        argument: Id<ast::Expr>,
        hint: Option<semantic_types::TypeId>,
    ) -> thir::Expr {
        let checked = self.check_expr(argument, hint);
        if checked.ty == semantic_types::TypeId::VOID {
            let written = self.checker.module().ast.exprs.span(argument);
            let message = "this expression has no value to pass";
            self.checker
                .error(diagnostics::INVALID_OPERATION, message, written);
            return thir::Expr::INVALID;
        }
        checked
    }

    /// Check and evaluate a value argument needed while compiling.
    fn const_call_argument(
        &mut self,
        argument: Id<ast::Expr>,
        ty: semantic_types::TypeId,
        checked_early: Option<thir::Expr>,
    ) -> Option<semantic_types::CheckedConstant> {
        let checked = self.check_in_constant(|builder| match checked_early {
            Some(checked) => builder.require(checked, argument, ty),
            None => builder.check_required(argument, ty),
        });
        let written = self.checker.module().ast.exprs.span(argument);
        match self.known_constant(checked, written) {
            Some(semantic_types::CheckedConstant::Known(semantic_types::Constant {
                value: constant::Value::Aggregate(_),
                ..
            })) => {
                self.checker
                    .not_supported(written, "aggregate values as `const` arguments");
                None
            }
            Some(semantic_types::CheckedConstant::Known(semantic_types::Constant {
                value: constant::Value::Reference(_),
                ..
            })) => {
                self.checker
                    .not_supported(written, "references as `const` arguments");
                None
            }
            value => value,
        }
    }
}

/// Where the first parameter of `signature`, in `tree`, that a copy is
/// made for is written, if it has one: a type parameter, its owner's
/// (`fn Box<T>::name`) or its own (`<T>`), or a `const` parameter.
pub fn first_copy_parameter(tree: &ast::Tree, signature: ast::Signature) -> Option<Span> {
    let lists = &tree.children.lists;
    let mut type_parameters =
        (lists.items(signature.owner_parameters)).chain(lists.items(signature.type_parameters));
    if let Some(parameter) = type_parameters.next() {
        return Some(tree.children.names.span(parameter));
    }
    let mut parameters = tree.children.lists.items(signature.parameters);
    let parameter = parameters.find(|&parameter| tree.children.params[parameter].constant)?;
    Some(tree.children.params.span(parameter))
}
