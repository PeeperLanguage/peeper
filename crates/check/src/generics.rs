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
use model::entries::ParameterKind;
use model::semantic_types;
use model::semantic_types::ConstArgument;
use model::semantic_types::Type;
use model::semantic_types::TypeId;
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
    pub(crate) fn resolve_type_argument(&mut self, argument: Id<ast::Expr>) -> TypeId {
        let resolved = self.expression_type(argument);
        let span = self.module().ast.exprs.span(argument);
        let resolved = self.type_argument(resolved, span);
        self.value_type_at(resolved, span)
    }

    /// `ty`, a type argument written or found at `span`, when a copy can be
    /// made for it; an owned interface is reported.
    pub(crate) fn type_argument(&mut self, ty: TypeId, span: Span) -> TypeId {
        if self.is_interface(ty) {
            return self.not_supported(span, "owned interfaces as type arguments");
        }
        ty
    }

    /// The receiver or written owner supplies its own already-bound types.
    fn find_owner_arguments(&self, owner_type: Option<TypeId>, found: &mut [Option<TypeId>]) {
        if let Some(owner_type) = owner_type
            && !found.is_empty()
        {
            let arguments = self.tables.types[owner_type].arguments();
            for (found, given) in found.iter_mut().zip(self.tables.types.arguments(arguments)) {
                if let ConstArgument::Type(ty) = *given {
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
    types: &'a [TypeId],
    first: usize,
) -> impl Iterator<Item = (usize, ParameterKind, TypeId)> + 'a {
    function
        .typed_parameters(types)
        .skip(first)
        .enumerate()
        .filter_map(|(place, (kind, ty))| {
            let ty = ty?;
            (kind != ParameterKind::Variadic).then_some((place, kind, ty))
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
    pub(crate) fn written_type_argument(&mut self, argument: Id<ast::Expr>) -> TypeId {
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

    /// Resolve the type and `const` arguments of a generic call. `owner_type`
    /// supplies the receiver's or written owner's arguments. `first` skips
    /// the receiver when matching the written arguments to parameters.
    ///
    /// Keep arguments checked during inference in `checked_early` so the
    /// call checks each expression once. A failed input leaves the known
    /// parameter types available for diagnostics but produces no copy.
    ///
    /// The signature id belongs to the shared copy. Only a caller that
    /// wrote an alias needs a separate signature with its own names.
    #[expect(clippy::too_many_arguments, reason = "each is one fact of the call")]
    pub(crate) fn copy_called(
        &mut self,
        definition: DefId,
        pattern: TypeId,
        type_arguments: List<ast::Type>,
        arguments: &[Id<ast::Expr>],
        first: usize,
        owner_type: Option<TypeId>,
        missing_type: &mut Option<String>,
        checked_early: &mut Vec<Option<thir::Expr>>,
        span: Span,
    ) -> (Option<DeclarationCopy>, TypeId, Option<Type>) {
        let modules = self.checker.modules;
        let entry = model::program::entry(modules, definition);
        let function_entry = entry.function();
        let Type::Function {
            parameters,
            result,
            variadic,
            ..
        } = &self.checker.tables.types[pattern]
        else {
            return (None, pattern, None);
        };
        // A short call still checks the supplied arguments. The caller reports the count.
        let required = function_entry.parameters.len() - first - usize::from(*variadic);
        let parameters = parameters.clone();
        let result = *result;
        // In Box<T>::method<U>, T comes before U in the copy key.
        let owner_count = function_entry.owner_parameters;
        let type_parameters = owner_count + function_entry.type_parameters;
        let mut failed = arguments.len() < required;
        let mut types_found = vec![None; type_parameters];
        self.checker
            .find_owner_arguments(owner_type, &mut types_found[..owner_count]);
        if !type_arguments.is_empty() {
            let own = &mut types_found[owner_count..];
            if type_arguments.len() == own.len() {
                let tree = &self.checker.module().ast;
                let written_types = tree.children.lists.items(type_arguments);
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
        // A failed argument keeps its slot so later parameters still line up.
        let mut given = vec![ConstArgument::Type(TypeId::INVALID); entry.copy_parameters.len()];
        let mut has_alias = false;
        for (index, found) in types_found.into_iter().enumerate() {
            if let Some(ty) = found {
                let ty = self.checker.type_argument(ty, span);
                failed |= ty == TypeId::INVALID;
                has_alias |= self.checker.tables.types.real(ty) != ty;
                given[index] = ConstArgument::Type(ty);
            } else if !failed {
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
        let declared = function_entry.typed_parameters(&parameters).skip(first);
        let constants = arguments.iter().enumerate().zip(declared).filter_map(
            |((place, &argument), (kind, ty))| {
                matches!(kind, ParameterKind::Type | ParameterKind::Constant)
                    .then_some((place, argument, ty))
            },
        );
        for (index, (place, argument, ty)) in (type_parameters..given.len()).zip(constants) {
            let Some(mut ty) = ty else {
                let ty = self.written_type_argument(argument);
                failed |= ty == TypeId::INVALID;
                given[index] = ConstArgument::Type(self.checker.tables.types.real(ty));
                continue;
            };
            let dependent = self.checker.tables.types.is_open(ty);
            if dependent {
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
            let Some(mut constant) = value else {
                failed = true; // reported
                continue;
            };
            // A `const n: T` contributes T to the key a second time, in n's type.
            if dependent && let semantic_types::CheckedConstant::Known(value) = &mut constant {
                value.ty = self.checker.tables.types.real(value.ty);
            }
            given[index] = ConstArgument::Value(constant);
        }
        if failed && !self.checker.tables.types.is_open(pattern) {
            return (None, pattern, None);
        }
        let written = DeclarationCopy {
            definition,
            arguments: self.checker.tables.types.const_arguments(&given),
        };
        if failed {
            let ty =
                self.checker
                    .in_call_signature(written, span, SignatureCheck::Project(pattern));
            return (None, ty, None);
        }
        // Dependent inputs and recovery use the written types. Only the
        // key for the shared body needs their underlying types.
        let mut copy = written;
        if has_alias {
            let types = &mut self.checker.tables.types;
            for argument in &mut given[..type_parameters] {
                if let ConstArgument::Type(ty) = argument {
                    *ty = types.real(*ty);
                }
            }
            copy.arguments = types.const_arguments(&given);
        }
        let ty = self.checker.function_type_given(
            copy,
            pattern,
            span,
            self.function_use(),
            written.arguments,
        );
        let named = has_alias.then(|| {
            let slots = parameters.into_iter().chain([result]);
            self.checker.signature_as_written(ty, written, slots)
        });
        (Some(copy), ty, named)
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
        parameters: impl Iterator<Item = (usize, ParameterKind, TypeId)>,
        types_found: &mut [Option<TypeId>],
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
                if checked.ty != TypeId::INVALID {
                    builder.checker.tables.types.find_parameters(
                        ty,
                        checked.ty,
                        definition,
                        types_found,
                    );
                }
                checked
            };
            let checked = if kind == ParameterKind::Constant {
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
        hint: Option<TypeId>,
    ) -> thir::Expr {
        let checked = self.check_expr(argument, hint);
        if checked.ty == TypeId::VOID {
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
        ty: TypeId,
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
