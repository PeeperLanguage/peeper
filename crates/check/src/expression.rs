//! Checking expressions into THIR. Each expression gets its type, and an
//! operation on values known at compile time is folded to its value.

pub(crate) mod borrows;
pub(crate) mod entries;
pub(crate) mod expected;
mod literals;
mod names;
pub(crate) mod operators;
pub(crate) mod places;

use arena::Id;
use diagnostics::Code;
use diagnostics::Diagnostic;
use diagnostics::fix::Fix;
use mir::constant;
use model::semantic_types::CheckedConstant;
use model::semantic_types::Constant;
use model::semantic_types::Conversion;
use model::semantic_types::Type;
use model::semantic_types::TypeId;
use model::thir::Expr;
use model::thir::ExprKind;
use source::Span;
use tree::ast;
use tree::operators::Precedence;

use crate::builder;
use crate::conformance::Conformance;
use crate::declaration::ArgumentRole;
use crate::expression::expected::Target;
use expected::Expected;
use expected::PartialType;

/// The value of a constant as an expression: each copy's, when only its
/// type is known.
pub(crate) fn constant_expr(constant: Option<CheckedConstant>) -> Expr {
    match constant {
        Some(CheckedConstant::Known(Constant { ty, value })) => Expr {
            ty,
            kind: ExprKind::Constant(value),
        },
        Some(CheckedConstant::PerCopy(ty)) => Expr {
            ty,
            kind: ExprKind::Undecided,
        },
        None => Expr::INVALID,
    }
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// Keep evaluated operands for loan checking, even if the operation failed.
    pub(crate) fn failed_expr(&mut self, ty: TypeId, operands: &[std::num::NonZeroU32]) -> Expr {
        Expr {
            ty,
            kind: ExprKind::Invalid(self.body.children.lists.add(operands)),
        }
    }

    /// `expression` (`check_expr`), added to the body.
    pub(crate) fn add_expr(
        &mut self,
        expression: Id<ast::Expr>,
        expected: Option<TypeId>,
    ) -> Id<Expr> {
        let checked = self.check_expr(expression, expected);
        self.body
            .add(checked, self.checker.module().ast.exprs.span(expression))
    }

    /// Whether `value` gives no value, as a call of a function without a
    /// result does, after reporting that it has none to `purpose`.
    pub(crate) fn reports_no_value(&mut self, value: Id<Expr>, purpose: &str) -> bool {
        if !self.body.exprs[value].ty.gives_no_value() {
            return false;
        }
        let span = self.body.exprs.span(value);
        let message = format!("this expression has no value to {purpose}");
        self.checker
            .error(diagnostics::INVALID_OPERATION, message, span);
        true
    }

    /// `expression` (`check_required`), added to the body.
    pub(crate) fn add_required(&mut self, expression: Id<ast::Expr>, ty: TypeId) -> Id<Expr> {
        let checked = self.check_required(expression, ty);
        self.body
            .add(checked, self.checker.module().ast.exprs.span(expression))
    }

    /// `expr`, checked from `expression`, as a value of the type `to`, which
    /// its type converts to without `as` (`Types::conversion`), else the
    /// mismatch and the conversion that failed. The caller chooses the help.
    fn coerce(
        &mut self,
        expr: Expr,
        expression: Id<ast::Expr>,
        to: TypeId,
    ) -> Result<Expr, (Diagnostic, Conversion)> {
        let span = self.checker.module().ast.exprs.span(expression);
        let (found, conversion) = match self.convert_implicitly(expr, span, to) {
            Ok(converted) => return Ok(converted),
            Err((original, conversion)) => (original.ty, conversion),
        };
        let message = self.mismatch_message(to, found);
        let types = &self.checker.tables.types;
        let mismatch = self.type_error(
            diagnostics::TYPE_MISMATCH,
            message,
            span,
            expression,
            found,
            |ty| {
                types
                    .read_conversion(ty, to)
                    .is_some_and(Conversion::is_implicit)
            },
        );
        Err((mismatch, conversion))
    }

    /// On failure keep the original value. Two operands may still have
    /// a common type if the conversion works in the other direction.
    pub(crate) fn convert_implicitly(
        &mut self,
        expr: Expr,
        span: Span,
        to: TypeId,
    ) -> Result<Expr, (Expr, Conversion)> {
        // A failed result can still contain a block with valid statements.
        if expr.ty == to || expr.ty == TypeId::INVALID {
            return Ok(expr);
        }
        if to == TypeId::INVALID {
            return Ok(Expr::INVALID);
        }
        let conversion = self.checker.tables.types.conversion(expr.ty, to);
        if !conversion.1.is_implicit() {
            return Err((expr, conversion.1));
        }
        Ok(self
            .convert(expr, span, to, conversion)
            .expect("only a refused conversion returns None"))
    }

    /// The message for a value of the type `found` where one of `expected`
    /// is needed.
    pub(crate) fn mismatch_message(&self, expected: TypeId, found: TypeId) -> String {
        let (expected, found) = self.checker.type_texts(expected, found);
        format!("mismatched types: expected `{expected}`, found `{found}`")
    }

    /// A cast is the fallback when the caller has no better fix, such as
    /// giving a left literal the right operand's type (`1i64 + x`).
    pub(crate) fn help_cast(
        &mut self,
        mismatch: Diagnostic,
        expression: Id<ast::Expr>,
        conversion: Conversion,
        to: TypeId,
    ) -> Diagnostic {
        if !conversion.requires_cast() {
            return mismatch;
        }
        let Some(target) = self.checker.cast_text(to) else {
            return mismatch;
        };
        let suffix = format!(" as {target}");
        let Some(fixes) = self.append_fixes(expression, &suffix, Precedence::Cast) else {
            return mismatch;
        };
        let help = match conversion {
            Conversion::Retype => format!("add `as {target}` to change the type explicitly"),
            _ => format!("add `as {target}` to convert, which can change the value"),
        };
        mismatch.guess(help, fixes)
    }

    /// Construction and explicit conversion produce a value. Keeping the
    /// original place would let a borrow of the result mutate the input.
    fn retype(&mut self, expr: Expr, span: Span, to: TypeId) -> Expr {
        if expr.is_invalid() {
            return expr;
        }
        let kind = match expr.kind {
            ExprKind::Constant(_) => expr.kind,
            _ => ExprKind::Convert(self.body.add(expr, span)),
        };
        Expr { ty: to, kind }
    }

    /// Apply the operation chosen by `Types::conversion` once, at `target`.
    /// Any optional layers between `to` and `target` only wrap the result.
    pub(crate) fn convert(
        &mut self,
        expr: Expr,
        span: Span,
        to: TypeId,
        (target, conversion): (TypeId, Conversion),
    ) -> Option<Expr> {
        if target != to {
            let Type::Optional { value } = self.checker.tables.types[to] else {
                unreachable!("only optionals wrap a converted value")
            };
            let held = self.convert(expr, span, value, (target, conversion))?;
            return Some(Expr {
                ty: to,
                kind: ExprKind::Variant {
                    case: model::layout::OPTIONAL_HOLDS,
                    payload: Some(self.body.add(held, span)),
                },
            });
        }
        let kind = match conversion {
            Conversion::Same => expr.kind,
            Conversion::Retype => return Some(self.retype(expr, span, to)),
            Conversion::Implicit(cast) | Conversion::NeedsCast(cast) => match expr.kind {
                ExprKind::Constant(constant) => {
                    let types = &self.checker.tables.types;
                    ExprKind::Constant(crate::fold::conversions::convert(
                        cast,
                        &types[expr.ty],
                        &types[to],
                        &constant,
                    ))
                }
                _ => ExprKind::Convert(self.body.add(expr, span)),
            },
            Conversion::Undecided => ExprKind::Convert(self.body.add(expr, span)),
            Conversion::Reborrow => return Some(self.reborrow(expr, span, to)),
            Conversion::ToInterface => return Some(self.interface_conversion(expr, span, to)),
            Conversion::Refused => return None,
        };
        Some(Expr { ty: to, kind })
    }

    /// Check conformance for either interface conversion. An own check has
    /// no method table when it only checked signatures, and is not lowered.
    fn interface_conversion(&mut self, expr: Expr, span: Span, to: TypeId) -> Expr {
        let types = &self.checker.tables.types;
        let (target, interface, share_mutable) = match (&types[expr.ty], &types[to]) {
            (_, Type::Interface { .. }) => (expr.ty, to, false),
            (
                &Type::Reference {
                    mutable: from_mutable,
                    target,
                },
                &Type::InterfaceReference { mutable, interface },
            ) => (target, interface, from_mutable && !mutable),
            _ => unreachable!("a reference converts to an interface reference"),
        };
        let implementation =
            match self
                .checker
                .interface_conformance(target, interface, span, self.function_use())
            {
                None => return Expr::INVALID, // reported
                Some(Conformance::SignatureOnly) => {
                    return Expr {
                        ty: to,
                        kind: ExprKind::Undecided,
                    };
                }
                Some(Conformance::Implemented(id)) => id,
            };
        let reference = if to == interface {
            self.owned_interface_reference(expr, span)
        } else if share_mutable {
            // A `&mut T` made a `&I` is lent as `&T`, so it can be lent twice.
            let shared = self.checker.reference_type(false, target);
            let expr = self.reborrow(expr, span, shared);
            self.body.add(expr, span)
        } else {
            let reference = self.body.add(expr, span);
            self.reborrow_in_place(reference);
            reference
        };
        Expr {
            ty: to,
            kind: ExprKind::ToInterface {
                reference,
                implementation,
            },
        }
    }

    /// An owned interface borrows the hidden storage itself. Even when
    /// the stored value holds an interface, this address is one word.
    fn owned_interface_reference(&mut self, expr: Expr, span: Span) -> Id<Expr> {
        let target = expr.ty;
        let variable = self.add_hidden_variable(target, true, span);
        let value = self.body.add(expr, span);
        let kind = ExprKind::Temporary { variable, value };
        let stored = self.body.add(Expr { ty: target, kind }, span);
        let ty = self.checker.tables.types.intern(Type::Reference {
            mutable: true,
            target,
        });
        let reference = Expr {
            ty,
            kind: ExprKind::Borrow(stored),
        };
        self.body.add(reference, span)
    }

    /// The THIR of `expression`, as a value of the type `ty`, or that
    /// converts to it without `as` (`coerce`); a mismatch is reported.
    pub(crate) fn check_required(&mut self, expression: Id<ast::Expr>, ty: TypeId) -> Expr {
        let checked = self.check_expr(expression, Some(ty));
        self.require(checked, expression, ty)
    }

    /// The THIR of `expression`, not yet added to the body, so that a folded
    /// operation leaves no nodes for its operands. `target` is the type a
    /// number literal without a suffix takes, if any; the value may have
    /// another type.
    pub(crate) fn check_expr<'t>(
        &mut self,
        expression: Id<ast::Expr>,
        target: impl Into<Expected<'t>>,
    ) -> Expr {
        let checked = self.check_may_leave(expression, target);
        self.value_or_exit(expression, checked)
    }

    #[inline(always)]
    pub(crate) fn value_or_exit(&mut self, expression: Id<ast::Expr>, checked: Expr) -> Expr {
        if checked.ty != TypeId::NEVER {
            return checked;
        }
        crate::concepts::leaving::report_never_value(self, &checked, expression);
        // The missing value is an error, but the exit still ends this path.
        let exit = self
            .body
            .add(checked, self.checker.module().ast.exprs.span(expression));
        self.failed_expr(TypeId::INVALID, &[exit.into()])
    }

    /// `expression`, which may leave and so give no value (`check_expr`
    /// reports one that does): a statement, a way of a choice, or what
    /// parentheses or `unsafe` pass on.
    #[inline(always)]
    pub(crate) fn check_may_leave<'t>(
        &mut self,
        expression: Id<ast::Expr>,
        hint: impl Into<Expected<'t>>,
    ) -> Expr {
        self.check_with_target(expression, hint.into())
            .expect("a supplied target resolves every expression")
    }

    /// An unplaced argument can stop before checking a child that needs
    /// a type or a constant scope. Ordinary expressions always have a target.
    #[deny(
        clippy::wildcard_enum_match_arm,
        clippy::match_wildcard_for_single_variants
    )]
    pub(crate) fn check_with_target<'t>(
        &mut self,
        expression: Id<ast::Expr>,
        context: impl Into<Target<'t>>,
    ) -> Result<Expr, PartialType> {
        // A long chain of operators, calls or parentheses is a deep recursion.
        let checked = source::grow_stack(|| {
            let mut context = context.into();
            let (hint, accepts_type, pending) = match &mut context {
                Target::Known(hint) => (Some(*hint), false, None),
                Target::Projected(slot) => (Some(Expected::Infer), false, Some(&mut **slot)),
                Target::Resolved(..) => (Some(Expected::Unknown), false, None),
                Target::Unplaced { accepts_type, .. } => (None, *accepts_type, None),
            };
            let tree = &self.checker.module().ast;
            let span = tree.exprs.span(expression);
            // A literal can supply the T in ?T. A choice passes the full
            // target on to its ways, so `none` still sees the optional.
            let types = &self.checker.tables.types;
            let target = hint.map(Expected::target);
            let literal_hint = || match hint {
                Some(Expected::Exact(ty)) => {
                    Some(Expected::Exact(literals::literal_target(types, ty)))
                }
                _ => hint,
            };
            let literal_type = || literal_hint().map(Expected::target);
            let unknown = PartialType::Typed(TypeId::UNDECIDED);
            let number_target = || match literal_hint() {
                Some(hint) => Ok(hint),
                None => {
                    operators::leading_number(tree, expression).map_or(Ok(Expected::Unknown), Err)
                }
            };
            Ok(match tree.exprs[expression] {
                ast::Expr::ArrayLiteral(entries) => {
                    let expected = literal_type().ok_or_else(|| {
                        let length = CheckedConstant::PerCopy(self.checker.tables.types.usize);
                        PartialType::Typed(self.checker.array_type(TypeId::UNDECIDED, length, span))
                    })?;
                    crate::concepts::arrays::check_array_literal(
                        self, entries, expected, span, pending,
                    )
                }
                ast::Expr::Tuple(parts) => {
                    let expected = literal_type().ok_or_else(|| {
                        let fields = vec![TypeId::UNDECIDED; parts.len()];
                        let shape =
                            crate::concepts::tuples::tuple_type(self.checker, fields.into(), span);
                        self.composite_argument(expression, shape, accepts_type)
                    })?;
                    crate::concepts::tuples::check_tuple_literal(self, parts, expected, span)
                }
                ast::Expr::CaseTest { value, case } => {
                    crate::concepts::enums::check_case_test(self, value, case)
                }
                ast::Expr::Char { .. } => crate::concepts::chars::check_char_literal(self, span),
                ast::Expr::OrElse { value, fallback } => {
                    // The fallback may leave the function, forbidden in a constant.
                    target.ok_or(unknown)?;
                    crate::concepts::optionals::check_or_else(self, value, fallback)
                }
                ast::Expr::Pipe { value, target } => {
                    crate::concepts::pipes::check_pipe(self, value, target, span, context)?
                }
                ast::Expr::Return(value) => {
                    crate::concepts::leaving::check_return(self, value, span)
                }
                ast::Expr::Panic(message) => crate::concepts::leaving::check_panic(self, message),
                ast::Expr::Break => {
                    crate::concepts::leaving::check_jump(self, ExprKind::Break, span)
                }
                ast::Expr::Continue => {
                    crate::concepts::leaving::check_jump(self, ExprKind::Continue, span)
                }
                ast::Expr::Block(written) => {
                    let block = if !matches!(context, Target::Known(_))
                        && tree.blocks[written].statements.is_empty()
                        && let Some(tail) = tree.blocks[written].tail
                    {
                        let enclosing = self.open_block(tree.blocks.span(written));
                        let value = self.check_with_target(tail, context.value_only());
                        let closed = self.restore_scope(enclosing);
                        let checked = self.body.add(value?, tree.exprs.span(tail));
                        self.body.blocks[closed].tail = Some(checked);
                        closed
                    } else {
                        self.check_block(written, &mut target.ok_or(unknown)?)
                    };
                    Expr {
                        ty: self.block_type(block),
                        kind: ExprKind::Block(block),
                    }
                }
                ast::Expr::If {
                    condition,
                    then,
                    otherwise,
                } => self.check_if(condition, then, otherwise, target.ok_or(unknown)?, span),
                ast::Expr::Match { subject, arms } => crate::concepts::matching::check_match(
                    self,
                    subject,
                    arms,
                    target.ok_or(unknown)?,
                    span,
                ),
                ast::Expr::Assign {
                    target,
                    op,
                    op_span,
                    value,
                } => (self.assign(target, op, value, op_span)).unwrap_or(Expr::INVALID),
                ast::Expr::Unsafe(value) => {
                    let enclosing = std::mem::replace(&mut self.in_unsafe, true);
                    let checked = self.check_with_target(value, context.value_only());
                    self.in_unsafe = enclosing;
                    return checked;
                }
                ast::Expr::Print { newline, values } => {
                    crate::concepts::printing::check_print(self, newline, values, span)
                }
                ast::Expr::Range(written) => {
                    let expected = literal_type().ok_or_else(|| {
                        PartialType::Typed(self.checker.range_type(TypeId::UNDECIDED, span))
                    })?;
                    crate::concepts::ranges::check_range(self, written, span, expected)
                }
                ast::Expr::RawAddress(place) => self.check_address(place, span),
                ast::Expr::StructLiteral { fields } => {
                    crate::concepts::structs::check_struct_literal(
                        self,
                        fields,
                        span,
                        literal_type().ok_or(PartialType::Struct)?,
                    )
                }
                // The path names the literal's type, or an enum case the
                // literal is the payload of.
                ast::Expr::TypedLiteral { path, literal }
                | ast::Expr::PathValue {
                    path,
                    value: literal,
                } => {
                    let written = tree.types.span(path);
                    let ty = if let ast::Type::Path(_) = tree.types[path] {
                        match self.checker.resolve_path(path) {
                            None => TypeId::INVALID, // reported
                            Some(resolved @ (model::thir::Symbol::Case { .. }, _, _)) => {
                                let Some((model::thir::Symbol::Case { place, .. }, Some(owner))) =
                                    self.checker.as_value_path(path, resolved)
                                else {
                                    // Reported; its fields still are checked.
                                    return Ok(self.check_expr(literal, Some(TypeId::INVALID)));
                                };
                                return Ok(crate::concepts::enums::check_case_payload(
                                    self, owner, place, written, literal, span,
                                ));
                            }
                            Some((symbol, _, arguments)) => {
                                let named = self.checker.path_type(path, symbol, arguments);
                                self.checker.value_type_at(named, written)
                            }
                        }
                    } else {
                        self.checker.resolve_value_type(path)
                    };
                    let types = &self.checker.tables.types;
                    if let Some(input) = types.distinct_target(ty) {
                        let checked = self.check_required(literal, input);
                        return Ok(self.retype(checked, tree.exprs.span(literal), ty));
                    }
                    if matches!(tree.exprs[expression], ast::Expr::TypedLiteral { .. }) {
                        return Ok(self.check_expr(literal, Some(ty)));
                    }
                    if types.identity(ty).is_decided_per_copy() {
                        self.check_expr(literal, None);
                        return Ok(Expr {
                            ty,
                            kind: ExprKind::Undecided,
                        });
                    }
                    if ty != TypeId::INVALID {
                        let text = tree.file.slice(written);
                        let message = format!("`{text}` is not a distinct type or enum case");
                        self.checker
                            .error(diagnostics::INVALID_OPERATION, message, written);
                    }
                    self.check_expr(literal, Some(TypeId::INVALID));
                    Expr::INVALID
                }
                ast::Expr::Name { .. } => {
                    let symbol = if accepts_type {
                        let symbol = self
                            .lookup(span)
                            .ok_or(PartialType::Unresolved(TypeId::UNDECIDED))?;
                        if symbol.is_type() {
                            let ty = self.checker.resolved_type_name(span, Some(symbol));
                            return Err(PartialType::TypeArgument(ty));
                        }
                        Some(symbol)
                    } else {
                        self.resolve(span)
                    };
                    let value = self.check_symbol_value(symbol, span);
                    if let Target::Unplaced {
                        independent_type, ..
                    } = context
                    {
                        *independent_type = Some(value.ty); // A name has no operands.
                    }
                    value
                }
                ast::Expr::Number => self.check_number(span, None, number_target()?),
                ast::Expr::Parentheses(inner) => return self.check_with_target(inner, context),
                ast::Expr::Unary { op, value } => {
                    let expected = number_target()?;
                    self.check_operands(
                        context,
                        |_| Some(PartialType::Unary(op)),
                        |builder| builder.check_unary(op, value, span, expected),
                    )?
                }
                ast::Expr::Binary {
                    op,
                    op_span,
                    left,
                    right,
                } => {
                    // In `1 + x` the type of x can already rule out a parameter.
                    // A shift count cannot tell us the width of its left operand.
                    let hint = match hint {
                        None if !op.shifts()
                            && unsuffixed_literal(tree, left).is_some()
                            && operators::leading_number(tree, right).is_none() =>
                        {
                            Expected::Unknown
                        }
                        _ => number_target()?,
                    };
                    self.check_operands(
                        context,
                        |_| {
                            Some(if op.compares() {
                                PartialType::Typed(TypeId::BOOL)
                            } else {
                                PartialType::Binary(op)
                            })
                        },
                        |builder| builder.check_binary(op, op_span, left, right, hint),
                    )?
                }
                ast::Expr::Invalid => Expr::INVALID, // the parser reported it
                // Only an argument that takes a type reads one.
                ast::Expr::Type(ty) => {
                    if accepts_type {
                        return Err(PartialType::TypeArgument(self.checker.resolve_type(ty)));
                    }
                    let message = format!("`{}` is a type, not a value", tree.file.slice(span));
                    let mut diagnostic = Diagnostic::new(diagnostics::INVALID_OPERATION, message)
                        .label(self.checker.current_declaration(), span, "");
                    // `*p` of a variable `p` reads as C's dereference, which
                    // is written `p.*`.
                    if let ast::Type::Pointer {
                        target: Some(target),
                    } = tree.types[ty]
                        && let ast::Type::Name = tree.types[target]
                        && let name = tree.file.slice(tree.types.span(target))
                        && self.innermost.contains_key(name)
                    {
                        let help = format!("write `{name}.*` to use the value `{name}` points to");
                        diagnostic = diagnostic.help(help, Vec::new());
                    }
                    self.checker.report(diagnostic);
                    Expr::INVALID
                }
                // A function as a value is refused, so a type's arguments
                // before it are needed only by a case.
                ast::Expr::Path(path) => {
                    let Some(found) = self.checker.resolve_path(path) else {
                        return Ok(Expr::INVALID);
                    };
                    if found.0.is_type() && accepts_type {
                        let ty = self.checker.path_type(path, found.0, found.2);
                        return Err(PartialType::TypeArgument(ty));
                    }
                    match self.checker.as_value_path(path, found) {
                        Some((model::thir::Symbol::Case { place, .. }, Some(owner))) => {
                            crate::concepts::enums::check_case_value(self, owner, place, span)
                        }
                        found => self.check_symbol_value(found.map(|(symbol, _)| symbol), span),
                    }
                }
                ast::Expr::Call {
                    callee,
                    type_arguments,
                    arguments,
                } => {
                    let arguments: Vec<Id<ast::Expr>> =
                        tree.children.lists.items(arguments).collect();
                    self.check_call(callee, type_arguments, &arguments, span, context)?
                }
                ast::Expr::Selector { value, field } => self.check_field(value, field, span),
                ast::Expr::Spread(values) => {
                    self.add_expr(values, None); // for its own errors
                    let message = "`...` spreads into an array literal or a `...` parameter";
                    self.checker
                        .error(diagnostics::INVALID_OPERATION, message, span);
                    Expr::INVALID
                }
                ast::Expr::Index { value, index } => {
                    if accepts_type
                        && let ArgumentRole::Type(ty) = self.expression_type(expression, false)
                    {
                        return Err(PartialType::TypeArgument(ty));
                    }
                    self.check_index(value, index, span)
                }
                ast::Expr::Dereference(value) => self.check_dereference(value, span),
                ast::Expr::Reference { mutable, value } => {
                    let expected = literal_type().ok_or_else(|| {
                        let shape = self.checker.reference_type(mutable, TypeId::UNDECIDED);
                        self.composite_argument(expression, shape, accepts_type)
                    })?;
                    self.check_reference(mutable, value, span, expected)
                }
                ast::Expr::None => self.check_none(span, target.ok_or(PartialType::None)?),
                ast::Expr::Bool(value) => Expr {
                    ty: TypeId::BOOL,
                    kind: ExprKind::Constant(constant::Value::Bool(value)),
                },
                ast::Expr::String(kind) => {
                    let ty = match kind {
                        ast::StringKind::Plain => TypeId::STR,
                        ast::StringKind::C => TypeId::CSTR,
                    };
                    self.string_literal(span, ty)
                }
                ast::Expr::Cast { value, ty } => self.check_cast(value, ty, span),
            })
        });
        // The parser or another declaration may own the error. A constant
        // can reach lowering before the enclosing function is finished.
        if let Ok(value) = &checked {
            self.body.has_errors |= value.is_invalid();
        }
        checked
    }

    fn composite_argument(
        &mut self,
        expression: Id<ast::Expr>,
        shape: TypeId,
        accepts_type: bool,
    ) -> PartialType {
        if accepts_type {
            match self.expression_type(expression, false) {
                ArgumentRole::Type(ty) => return PartialType::TypeArgument(ty),
                ArgumentRole::Unresolved => return PartialType::Unresolved(shape),
                ArgumentRole::Value => {}
            }
        }
        PartialType::Typed(shape)
    }

    /// The expression `&value`, or `&mut value` when `mutable`, at `span`.
    fn check_reference(
        &mut self,
        mutable: bool,
        value: Id<ast::Expr>,
        span: Span,
        expected: Option<TypeId>,
    ) -> Expr {
        let tree = &self.checker.module().ast;
        if let ast::Expr::Index { index, .. } = tree.exprs[value]
            && tree.written_range(index).is_some()
        {
            return self.check_slice(mutable, value);
        }
        // `&5` where a `&i64` is wanted lends an `i64`, and `&[5]` where a
        // `&[]i64` is wanted an array of `i64`s.
        let target = expected.and_then(|ty| {
            let types = &self.checker.tables.types;
            let slice = matches!(types[ty], Type::Slice { .. });
            types[ty]
                .pointee()
                .or((slice || ty == TypeId::INVALID).then_some(ty))
        });
        let place = self.add_expr(value, target);
        let named = tree.unparenthesized(value);
        if let ast::Expr::Name { .. } | ast::Expr::Path(_) = tree.exprs[named]
            && let Expr {
                ty,
                kind: ExprKind::Constant(_),
            } = self.body.exprs[place]
        {
            // A write through the reference would change every use.
            if mutable {
                let name = tree.file.slice(tree.exprs.span(named));
                let message = format!("cannot mutably borrow constant `{name}`");
                self.checker
                    .error(diagnostics::CONSTANT_REASSIGNMENT, message, span);
                return Expr::INVALID;
            }
            // Its value is kept for the whole run, so it needs no temporary.
            return Expr {
                ty: self.checker.reference_type(false, ty),
                kind: ExprKind::Borrow(place),
            };
        }
        // `len` has no storage.
        if mutable
            && let ast::Expr::Selector { .. } = tree.exprs[named]
            && let Some(message) = self.fixed_length(place)
        {
            self.checker
                .error(diagnostics::INVALID_ASSIGNMENT, message, span);
            return Expr::INVALID;
        }
        self.check_borrow(mutable, place)
    }

    /// `checked`, from `expression`, as a value of the type `ty` (`coerce`);
    /// a mismatch is reported, with a guess that adds `as` when only `as`
    /// converts it.
    pub(crate) fn require(&mut self, checked: Expr, expression: Id<ast::Expr>, ty: TypeId) -> Expr {
        self.try_require(checked, expression, ty)
            .unwrap_or_else(|mismatch| {
                self.checker.report(mismatch);
                Expr::INVALID
            })
    }

    /// A caller can label the source of the expected type before reporting.
    pub(crate) fn try_require(
        &mut self,
        checked: Expr,
        expression: Id<ast::Expr>,
        ty: TypeId,
    ) -> Result<Expr, Diagnostic> {
        self.coerce(checked, expression, ty)
            .map_err(|(error, conversion)| self.help_cast(error, expression, conversion, ty))
    }

    /// The error `message` with `code` at `span`, for `operand` of the type
    /// `found`, which is not what is needed there. When `found` is a
    /// reference to a value of a type `accepts` takes, it helps to read that
    /// value with `.*`. An error that a value's type is not one its place
    /// takes is made here, so each such error gets the same help.
    pub(crate) fn type_error(
        &self,
        code: Code,
        message: String,
        span: Span,
        operand: Id<ast::Expr>,
        found: TypeId,
        accepts: impl Fn(TypeId) -> bool,
    ) -> Diagnostic {
        let diagnostic =
            Diagnostic::new(code, message).label(self.checker.current_declaration(), span, "");
        // Not a raw pointer's: it may be `none`, so `.*` is no safe fix.
        let Type::Reference { target, .. } = self.checker.tables.types[found] else {
            return diagnostic;
        };
        if !accepts(target) {
            return diagnostic;
        }
        let Some(fixes) = self.append_fixes(operand, ".*", Precedence::Call) else {
            return diagnostic;
        };
        diagnostic.help("add `.*` to use the value it points to", fixes)
    }

    /// The fixes that write `suffix`, an operator of the precedence
    /// `precedence`, after `operand`, in parentheses when it would join only
    /// the operand's last part: `&n.*` reads `n`, so `&n` needs `(&n).*`.
    /// A position that requires a name cannot take an operator.
    pub(crate) fn append_fixes(
        &self,
        operand: Id<ast::Expr>,
        suffix: &str,
        precedence: Precedence,
    ) -> Option<Vec<Fix>> {
        let tree = &self.checker.module().ast;
        let expression = &tree.exprs[operand];
        if matches!(expression, ast::Expr::Name { name_only: true }) {
            return None;
        }
        let span = tree.exprs.span(operand);
        let owner = self.checker.current_declaration();
        Some(if expression.precedence() >= precedence {
            vec![Fix::insert(owner, span.end, suffix)]
        } else {
            vec![
                Fix::insert(owner, span.start, "("),
                Fix::insert(owner, span.end, format!("){suffix}")),
            ]
        })
    }
}

/// The number literal at `expression` if it has no suffix.
pub(crate) fn unsuffixed_literal(
    tree: &ast::Tree,
    expression: Id<ast::Expr>,
) -> Option<literal::numeric::Literal<'_>> {
    let ast::Expr::Number = tree.exprs[expression] else {
        return None;
    };
    let literal = literal::numeric::split(tree.file.slice(tree.exprs.span(expression)));
    literal.suffix.is_empty().then_some(literal)
}
