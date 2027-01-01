//! Type and `const` parameters: finding the types a copy is made for, from
//! what is written or from a call's arguments; the copies themselves
//! (`copies`) and the constraints after `where` (`constraints`).

mod constraints;
pub(crate) mod copies;
pub(crate) mod uses;

use arena::{Id, List};
use ids::{DeclarationCopy, DefId};
use mir::constant;
use model::entries;
use model::entries::ParameterKind;
use model::semantic_types;
use model::semantic_types::{ConstArgument, Type, TypeId};
use model::thir;
use source::Span;
use tree::ast;

use super::builder;
use super::declaration::ArgumentRole;
use super::expression::expected::TypeContext;
use crate::{Callable, Checker};
use copies::SignatureCheck;

impl<'p> Checker<'_, 'p> {
    /// `ty`, a type argument written or found at `span`, when a copy can be
    /// made for it; an owned interface is reported.
    pub(crate) fn type_argument(&mut self, ty: TypeId, span: Span) -> TypeId {
        if self.is_interface(&self.tables.types[ty]) {
            return self.not_supported(span, "owned interfaces as type arguments");
        }
        ty
    }

    pub(crate) fn positional_type(&mut self, ty: TypeId, span: Span) -> TypeId {
        let ty = self.value_type_at(ty, span);
        self.type_argument(ty, span)
    }

    /// Each round may only add bindings. If an earlier placement is no
    /// longer certain, its dependent types are unsafe to report.
    pub(crate) fn bind_placed_types(
        &mut self,
        definition: DefId,
        given: &mut [ConstArgument],
        supplied: impl Fn(usize) -> Option<TypeId>,
    ) -> Result<bool, ()> {
        let function = model::program::entry(self.modules, definition).function();
        let mut changed = false;
        for (index, &position) in function.type_positions.iter().enumerate() {
            let Some(position) = position else { continue };
            let slot = function.owner_parameters + index;
            let ConstArgument::Type(current) = given[slot] else {
                unreachable!("a type parameter holds a type")
            };
            let ty = supplied(position);
            if ty == Some(current) {
                continue;
            }
            if self.tables.types[current]
                != (Type::Parameter {
                    definition,
                    place: slot as u32,
                })
            {
                return Err(());
            }
            if let Some(ty) = ty {
                given[slot] = ConstArgument::Type(ty);
                changed = true;
            }
        }
        Ok(changed)
    }

    /// Keep known parameter and result types when a call cannot make a copy.
    pub(crate) fn recover_signature(
        &mut self,
        definition: DefId,
        pattern: TypeId,
        given: &[ConstArgument],
        span: Span,
    ) -> TypeId {
        if !self.tables.types.is_open(pattern) {
            return pattern;
        }
        let written = DeclarationCopy {
            definition,
            arguments: self.tables.types.const_arguments(given),
        };
        self.in_call_signature(written, span, SignatureCheck::Project(pattern))
    }

    /// Whether the owner needs explicit arguments and which function, if any,
    /// needs its own angle list when all value arguments are supplied.
    pub fn explicit_type_arguments(
        &mut self,
        callable: Callable,
        span: Span,
    ) -> Option<(bool, Option<&'p entries::FunctionEntry>)> {
        let Callable {
            definition,
            owner,
            signature,
            receiver_bound,
        } = callable;
        let function = model::program::entry(self.modules, definition).function();
        let owner_count = function.owner_parameters;
        let mut found = vec![None; owner_count + function.type_positions.len()];
        self.find_owner_arguments(owner, &mut found[..owner_count]);
        let owner_supplied = found[..owner_count].iter().all(Option::is_some);
        if owner_supplied && function.angle_parameters().next().is_none() {
            return Some((false, None));
        }
        // `b.Map(x)` supplies self through the dot. `Box::Map(b, x)` writes it as an argument.
        let first = usize::from(receiver_bound);
        if function.parameters.len() > first {
            let checked = signature.or_else(|| self.declared_signature(definition, owner, span))?;
            let (parameters, _) = self.tables.types.parameters_and_result(checked);
            for (_, _, pattern) in fixed_values(function, parameters, first) {
                self.tables
                    .types
                    .find_parameters(pattern, pattern, definition, &mut found);
                if found.iter().all(Option::is_some) {
                    return Some((false, None));
                }
            }
        }
        let (owner_arguments, own) = found.split_at(owner_count);
        let explicit = function.angle_parameters().any(|i| own[i].is_none());
        // Writing the callable's list disables inference for the owner too.
        Some((
            !owner_supplied && (explicit || owner_arguments.iter().any(Option::is_none)),
            explicit.then_some(function),
        ))
    }

    /// The receiver or written owner supplies its own already-bound types.
    fn find_owner_arguments(&self, owner_type: Option<TypeId>, found: &mut [Option<TypeId>]) {
        if let Some(owner_type) = owner_type
            && !found.is_empty()
        {
            let arguments = self.tables.types.identity(owner_type).arguments();
            for (found, given) in found.iter_mut().zip(self.tables.types.arguments(arguments)) {
                if let ConstArgument::Type(ty) = *given {
                    *found = Some(ty);
                }
            }
        }
    }
}

/// Written positions of fixed values, for inference and constant evaluation.
fn fixed_values<'a>(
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
    /// Resolve a positional type argument or a constraint's subject.
    pub(crate) fn written_type_argument(&mut self, argument: Id<ast::Expr>) -> TypeId {
        let ArgumentRole::Type(ty) = self.expression_type(argument, true) else {
            unreachable!("a required type reports any value or missing name")
        };
        let span = self.checker.module().ast.exprs.span(argument);
        self.checker.positional_type(ty, span)
    }

    /// Resolve the type and `const` arguments of a generic call. `owner_type`
    /// supplies the receiver's or written owner's arguments. `first` skips
    /// the receiver when matching the written arguments to parameters.
    ///
    /// Keep arguments checked during inference in `checked_early` so the
    /// call checks each expression once. `folded_uses` keeps the effects
    /// of constant arguments in source order. A failed input leaves the known
    /// parameter types available for diagnostics but produces no copy.
    ///
    /// The signature id belongs to the shared copy. A caller may also
    /// need a signature with its own names.
    #[expect(clippy::too_many_arguments, reason = "each is one fact of the call")]
    pub(crate) fn copy_called(
        &mut self,
        (definition, entry): (DefId, &entries::Entry),
        pattern: TypeId,
        type_arguments: List<ast::Type>,
        arguments: &[Id<ast::Expr>],
        first: usize,
        short_call: Option<&mut Vec<ConstArgument>>,
        owner_type: Option<TypeId>,
        missing_type: &mut Option<String>,
        checked_early: &mut Vec<Option<thir::Expr>>,
        folded_uses: &mut Vec<(usize, Id<thir::Expr>)>,
        name_end: u32,
        span: Span,
    ) -> (Option<DeclarationCopy>, TypeId, Option<Type>) {
        let modules = self.checker.modules;
        let function_entry = entry.function();
        let Type::Function { parameters, .. } = &self.checker.tables.types[pattern] else {
            return (None, pattern, None);
        };
        let parameters = parameters.clone();
        let values = || fixed_values(function_entry, &parameters, first);
        // In Box<T>::method<U>, T comes before U in the copy key.
        let owner_count = function_entry.owner_parameters;
        let type_parameters = owner_count + function_entry.type_positions.len();
        let short = short_call.is_some();
        let mut failed = short;
        let mut types_found = vec![None; type_parameters];
        self.checker
            .find_owner_arguments(owner_type, &mut types_found[..owner_count]);
        // A missing argument can shift a written type. Wait for placement.
        if !short {
            for (slot, &position) in types_found[owner_count..]
                .iter_mut()
                .zip(&function_entry.type_positions)
            {
                if let Some(position) = position {
                    *slot = Some(self.written_type_argument(arguments[position - first]));
                }
            }
        }
        let own = &mut types_found[owner_count..];
        if !type_arguments.is_empty() {
            let count = function_entry.angle_parameters().count();
            if type_arguments.len() == count {
                let tree = &self.checker.module().ast;
                let written_types = tree.children.lists.items(type_arguments);
                for (index, written) in function_entry.angle_parameters().zip(written_types) {
                    own[index] = Some(self.checker.resolve_value_type(written));
                }
            } else {
                let function = model::program::declared_path(modules, definition);
                if count == 0 {
                    let message = format!("`{function}` takes its type arguments in parentheses");
                    self.checker
                        .error(diagnostics::WRONG_ARGUMENT_COUNT, message, span);
                } else {
                    self.checker.report_type_argument_count(
                        &function,
                        count,
                        type_arguments.len(),
                        span,
                    );
                }
                failed = true;
            }
        } else if !short && types_found.contains(&None) {
            failed |= self.infer_type_arguments(
                definition,
                arguments,
                values(),
                &mut types_found,
                checked_early,
            );
        }
        // A failed argument keeps its slot so later parameters still line up.
        // A missing argument can shift every value. Until the order is known
        // keep unbound types as written instead of inferring them by position.
        let mut given = if short && types_found.contains(&None) {
            let own = self.checker.own_arguments(definition);
            self.checker.tables.types.arguments(own).to_vec()
        } else {
            vec![ConstArgument::Type(TypeId::INVALID); entry.copy_parameters.len()]
        };
        for (index, found) in types_found.into_iter().enumerate() {
            if let Some(ty) = found {
                let ty = self.checker.type_argument(ty, span);
                failed |= ty == TypeId::INVALID;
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
        // A short call with positional types needs its bindings during
        // placement, before the scope of a constant argument is known.
        if let Some(bindings) = short_call
            && function_entry.parameters.contains(&ParameterKind::Type)
        {
            let signature = if owner_count != 0 || !type_arguments.is_empty() {
                self.checker
                    .recover_signature(definition, pattern, &given, span)
            } else {
                pattern
            };
            *bindings = given;
            return (None, signature, None);
        }
        // Short calls check constants after matching arguments to parameters.
        let constants = values().filter(|&(_, kind, _)| kind == ParameterKind::Constant);
        let known = if short { type_parameters } else { given.len() };
        for (index, (place, _, declared)) in (type_parameters..known).zip(constants) {
            let mut ty = declared;
            if self.checker.tables.types.is_open(ty) {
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
            let Some((mut value, uses)) = self.const_call_argument(
                definition,
                Some(first + place),
                arguments[place],
                TypeContext::Exact(ty),
                checked_early.get_mut(place).and_then(Option::take),
            ) else {
                failed = true; // reported
                continue;
            };
            self.checker
                .tables
                .types
                .bind_constant(&mut value, declared);
            given[index] = ConstArgument::Value(value);
            if let Some(uses) = uses {
                folded_uses.push((place, uses));
            }
        }
        if failed {
            let ty = self
                .checker
                .recover_signature(definition, pattern, &given, span);
            return (None, ty, None);
        }
        let (shared, written) = self
            .checker
            .tables
            .types
            .call_arguments(&mut given, owner_count..type_parameters);
        let copy = DeclarationCopy {
            definition,
            arguments: shared,
        };
        let called = DeclarationCopy {
            definition,
            arguments: written.unwrap_or(shared),
        };
        let usage = self.evaluation.function_use(self.checker);
        let ty = self
            .checker
            .function_type_given(copy, pattern, span, usage, called.arguments);
        let named = written.map(|_| {
            self.checker
                .tables
                .types
                .signature_as_written(ty, called, pattern)
        });
        self.checker
            .record_copy(name_end, called, ty, named.as_ref());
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
    pub(crate) fn inferred_argument<'t>(
        &mut self,
        argument: Id<ast::Expr>,
        hint: impl Into<TypeContext<'t>>,
    ) -> thir::Expr {
        let checked = self.check_may_leave(argument, hint);
        self.argument_value(argument, checked)
    }

    pub(crate) fn argument_value(
        &mut self,
        argument: Id<ast::Expr>,
        checked: thir::Expr,
    ) -> thir::Expr {
        let checked = self.value_or_exit(argument, checked);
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
    pub(crate) fn const_call_argument(
        &mut self,
        definition: DefId,
        position: Option<usize>,
        argument: Id<ast::Expr>,
        hint: TypeContext<'_>,
        checked_early: Option<thir::Expr>,
    ) -> Option<(semantic_types::CheckedConstant, Option<Id<thir::Expr>>)> {
        let inferred = checked_early.is_some() || matches!(hint, TypeContext::Candidates(_));
        let checked = self.check_in_constant(|builder| {
            // A failed declaration has an invalid type. An open parameter can
            // still demand a constant checked with the argument's own type.
            let ty = match hint {
                TypeContext::Exact(ty) => ty,
                TypeContext::Infer(_)
                | TypeContext::Unknown
                | TypeContext::Pending(_)
                | TypeContext::Candidates(_) => match &checked_early {
                    Some(value) => value.ty,
                    None => return builder.inferred_argument(argument, hint),
                },
            };
            builder.check_argument(
                argument,
                checked_early,
                ty,
                |_| (definition, None),
                position,
            )
        });
        let written = self.checker.module().ast.exprs.span(argument);
        if inferred && checked.is_invalid() {
            let (_, required, _) = self
                .body
                .expression_variables(&checked, &self.checker.tables.types);
            self.check_constant_reads(&required, written, "")?;
            return None;
        }
        let (constant, uses) = self.known_constant(checked, written, "")?;
        match constant {
            semantic_types::CheckedConstant::Known(semantic_types::Constant {
                value: constant::Value::Aggregate(_),
                ..
            }) => {
                self.checker
                    .not_supported(written, "aggregate values as `const` arguments");
                None
            }
            semantic_types::CheckedConstant::Known(semantic_types::Constant {
                value: constant::Value::Reference(_),
                ..
            }) => {
                self.checker
                    .not_supported(written, "references as `const` arguments");
                None
            }
            value => Some((value, uses)),
        }
    }
}

/// Where to report a forbidden type or constant parameter. A positional
/// marker is forbidden even when its angle declaration is missing.
pub(crate) fn first_copy_parameter(tree: &ast::Tree, signature: ast::Signature) -> Option<Span> {
    let lists = &tree.children.lists;
    let mut type_parameters =
        (lists.items(signature.owner_parameters)).chain(lists.items(signature.type_parameters));
    if let Some(parameter) = type_parameters.next() {
        return Some(tree.children.names.span(parameter));
    }
    let mut parameters = tree.children.lists.items(signature.parameters);
    let parameter = parameters.find(|&id| {
        let parameter = tree.children.params[id];
        parameter.constant || tree.is_type_parameter(parameter)
    })?;
    Some(tree.children.params.span(parameter))
}
