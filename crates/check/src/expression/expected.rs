//! The type supplied by context, and what can be known before it is supplied.

use arena::Id;
use model::Callee;
use model::entries::ParameterKind;
use model::semantic_types::{Type, TypeId, Types};
use model::thir;
use model::thir::{Expr, ExprKind};
use tree::ast;
use tree::operators::{BinaryOp, UnaryOp};

use super::literals;
use super::operators::{self, CandidateTypes, PendingOperators};
use crate::Checker;
use crate::builder;
use crate::concepts::structs;
use crate::fold::conversions;

/// What the surrounding code tells us about a value's type. In `let n: u8 = 7`
/// the literal must fit `u8`. In `let n = 7` we can infer its type. If a missing
/// argument leaves several types possible, choosing one could invent an error.
#[derive(Clone, Copy)]
pub(crate) enum TypeContext<'a> {
    /// For `sum(values: ...i64)`, `sum((1..3)...)` hints `range[i64]`.
    /// In `sum(({ a })...)` the same hint still lets `a` be an array.
    Infer(Option<TypeId>),
    Exact(TypeId),
    /// Before matching, an argument can still rule out a parameter.
    Pending(&'a PendingOperators<'a>),
    /// After matching, several possible types can remain.
    Candidates(&'a CandidateTypes),
    Unknown,
}

impl<'a> TypeContext<'a> {
    pub(super) fn has_alternatives(self) -> bool {
        matches!(self, Self::Candidates(_) | Self::Pending(_))
    }

    pub(crate) fn target(self) -> Option<TypeId> {
        match self {
            Self::Infer(_) => None,
            Self::Exact(ty) => Some(ty),
            Self::Candidates(_) | Self::Pending(_) | Self::Unknown => Some(TypeId::INVALID),
        }
    }

    pub(crate) fn literal_candidates(self) -> Option<impl Iterator<Item = TypeId> + 'a> {
        let Self::Candidates(choices) = self else {
            return None;
        };
        Some(choices.types.iter().copied())
    }
}

impl From<Option<TypeId>> for TypeContext<'_> {
    fn from(target: Option<TypeId>) -> Self {
        target.map_or(Self::Infer(None), Self::Exact)
    }
}

/// How to check an expression when its parameter is still in doubt.
/// Given `fn either(x: i32, const y: i32)`, the type of `read(n)` in
/// `either(read(n))` can fit both parameters. We can look up `read` once
/// and wait to check `n` until we know whether a constant is required.
pub(crate) enum Target<'a> {
    Known(TypeContext<'a>),
    Resolved(Callee, TypeId, Option<TypeId>),
    Unplaced {
        width: TypeContext<'a>,
        mixed: Option<&'a [(ParameterKind, Option<TypeId>)]>,
        accepts_type: bool,
        /// A type established without relying on the caller's control flow.
        /// It can locate even an argument whose evaluation failed.
        independent_type: &'a mut Option<PartialType>,
        steps: &'a mut Vec<DeferredStep>,
        /// Names up to this depth will already be visible when the next operand resumes.
        saved_names: &'a mut usize,
    },
}

impl<'a> Target<'a> {
    pub(super) fn hint(&self) -> Option<TypeContext<'a>> {
        match self {
            Self::Known(hint) => Some(*hint),
            Self::Resolved(..) => Some(TypeContext::Unknown),
            Self::Unplaced { .. } => None,
        }
    }

    pub(super) fn accepts_type(&self) -> bool {
        matches!(
            self,
            Self::Unplaced {
                accepts_type: true,
                ..
            }
        )
    }

    /// A literal can supply the T in ?T. A choice passes the full target
    /// to its branches, so `none` still sees the optional.
    pub(super) fn literal_hint(&self, types: &Types) -> Option<TypeContext<'a>> {
        match self.hint() {
            Some(TypeContext::Exact(ty) | TypeContext::Infer(Some(ty))) => {
                Some(TypeContext::Exact(literals::literal_target(types, ty)))
            }
            other => other,
        }
    }

    pub(crate) fn result(&self) -> Option<TypeId> {
        match self {
            Self::Known(hint) => hint.target(),
            Self::Unplaced { .. } => Some(TypeId::UNDECIDED),
            Self::Resolved(..) => unreachable!("only calls resume with a resolved callee"),
        }
    }

    /// The intermediate blocks and tests of a choice take its final type.
    pub(crate) fn join(&mut self, id: Id<Expr>) {
        if let Self::Unplaced { steps, .. } = self {
            steps.push(DeferredStep::Join(id));
        }
    }

    /// `unsafe` passes on a value, but cannot supply a type.
    pub(crate) fn value_only(mut self) -> Self {
        if let Self::Unplaced { accepts_type, .. } = &mut self {
            *accepts_type = false;
        }
        self
    }
}

impl<'a> From<TypeContext<'a>> for Target<'a> {
    fn from(hint: TypeContext<'a>) -> Self {
        Self::Known(hint)
    }
}

/// What the expression itself tells us before we know its expected type.
/// Given `fn optional(flag: bool, value: ?u8)`, `optional(none)` rules out
/// `flag` even though `none` alone cannot tell us the optional holds a `u8`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum PartialType {
    TypeArgument(TypeId),
    /// Its result can locate the argument before its operands have a scope.
    Call(Callee, TypeId, Option<TypeId>),
    /// An unknown name could stand for either a type or a value.
    Unresolved(TypeId),
    /// The operator constrains the result before its operands have a scope.
    Unary(UnaryOp),
    Binary(BinaryOp),
    Typed(TypeId),
    Number {
        integer: bool,
        float: bool,
    },
    None,
    Struct,
}

impl PartialType {
    /// `none` and `.{ x = 1 }` can be named even without a target type.
    pub(crate) fn literal_form(self) -> Option<&'static str> {
        match self {
            Self::None => Some("`none`"),
            Self::Struct => Some("a struct literal"),
            _ => None,
        }
    }

    /// `if ok { 1.0 } else { 2 }` still needs a float. A typed branch,
    /// as in `if ok { n } else { 2 }`, can also supply a minimum width.
    pub(crate) fn common(self, checker: &Checker<'_, '_>, other: Self) -> Option<Self> {
        match (self, other) {
            (Self::Typed(a), Self::Typed(b))
                if let Some(ty) = checker.tables.types.common_spelling(a, b) =>
            {
                Some(Self::Typed(ty))
            }
            (_, Self::Typed(ty)) if self.fits(checker, ty) => Some(other),
            (Self::Typed(ty), _) => other.fits(checker, ty).then_some(self),
            (
                Self::Number {
                    integer: i,
                    float: f,
                },
                Self::Number { integer, float },
            ) => {
                let integer = i && integer;
                let float = f && float;
                (integer || float).then_some(Self::Number { integer, float })
            }
            _ => (self == other).then_some(self),
        }
    }

    /// In `1 + n`, the number or operator constrains the result before
    /// checking the operands can settle its type.
    fn depends_on_operands(self) -> bool {
        match self {
            Self::Number { .. } | Self::Unary(_) | Self::Binary(_) => true,
            Self::TypeArgument(_)
            | Self::Call(..)
            | Self::Unresolved(_)
            | Self::Typed(_)
            | Self::None
            | Self::Struct => false,
        }
    }

    pub(crate) fn fits(self, checker: &Checker<'_, '_>, to: TypeId) -> bool {
        let types = &checker.tables.types;
        let to = if self.depends_on_operands() || matches!(self, Self::Struct) {
            literals::literal_target(types, to)
        } else {
            to
        };
        self.fits_target(checker, to)
    }

    /// For a sum going into `??u8`, the caller has already found `u8`.
    pub(super) fn fits_target(self, checker: &Checker<'_, '_>, to: TypeId) -> bool {
        let types = &checker.tables.types;
        match self {
            Self::TypeArgument(_) => false,
            _ if to == TypeId::INVALID || types.identity(to).is_decided_per_copy() => true,
            Self::Call(_, signature, _) => {
                let Type::Function { result, .. } = types[signature] else {
                    unreachable!("only a resolved function can be deferred")
                };
                Self::Typed(result).fits(checker, to)
            }
            Self::Typed(ty) | Self::Unresolved(ty) => {
                ty == TypeId::INVALID || types.conversion(ty, to).1.is_implicit()
            }
            Self::Unary(_) | Self::Binary(_)
                if types.is_open(to) || matches!(types.identity(to), Type::Interface { .. }) =>
            {
                true
            }
            Self::Unary(op) => operators::unary_takes(types, op, to),
            Self::Binary(op) => operators::unsupported_part(types, op, to).is_none(),
            Self::None => literals::none_value(types, to).is_some(),
            Self::Struct => structs::has_fields(checker, to),
            Self::Number { .. } => self.takes_type(types.identity(to)),
        }
    }
}

/// When an argument is missing, use each possible result to find which
/// parameter fits, then finish checking the expression without starting over.
/// Given `fn pair(flag: bool, value: (i32, ?u8))`, each call below lacks `flag`.
///
/// - `pair(if ok { (1, none) } else { (2, none) })`
/// - `pair(match opt { ?m => (m, none), none => (0, none) })`
/// - `pair({ let x = 1; (x, none) })`
/// - `pair(unsafe { (p.*, none) })`
///
/// Each `Value` can rule out `bool` before we know that `none` needs `?u8`.
/// To finish a value, restore its original `unsafe` permission and use `Enter`
/// and `Leave` to make `m` or `x` visible only in its own scope. `Join` gives
/// nested expressions the same result type as their branches.
pub(crate) enum DeferredStep {
    Value {
        written: Id<ast::Expr>,
        result: Id<Expr>,
        input: PartialType,
        block: Id<thir::Block>,
        /// A deferred operand must retain permission to use unsafe operations.
        pending_in_unsafe: Option<bool>,
    },
    Join(Id<Expr>),
    Enter(Vec<builder::Declared>),
    Leave(usize),
}

impl DeferredStep {
    pub(crate) fn values(
        steps: &[Self],
    ) -> impl Iterator<Item = (Id<ast::Expr>, PartialType, Id<Expr>)> {
        steps.iter().filter_map(|step| match step {
            &Self::Value {
                written,
                input,
                result,
                ..
            } => Some((written, input, result)),
            Self::Join(_) | Self::Enter(_) | Self::Leave(_) => None,
        })
    }
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// In `if b { 1.5 } else { 1 }` the whole may have no type yet. Keep the
    /// rejected value's location and checked type. Prefer a definite cause
    /// like `none` over a number whose width still depends on context.
    pub(crate) fn rejected_value(
        &self,
        written: Id<ast::Expr>,
        input: PartialType,
        value: &Expr,
        steps: &[DeferredStep],
        rejects: impl Fn(PartialType) -> bool,
    ) -> Option<(Id<ast::Expr>, PartialType, TypeId)> {
        let types = &self.checker.tables.types;
        let mut fallback = None;
        for (at, part, ty) in DeferredStep::values(steps)
            .map(|(at, part, result)| (at, part, self.body.exprs[result].ty))
            .chain(steps.is_empty().then_some((written, input, value.ty)))
            .filter(|&(_, part, _)| rejects(part))
        {
            let found = match part {
                PartialType::Typed(known) if !types.is_open(known) => known,
                _ => ty,
            };
            let rejected = (at, part, found);
            if part.literal_form().is_some()
                || !part.depends_on_operands() && found != TypeId::INVALID && !types.is_open(found)
            {
                return Some(rejected);
            }
            if fallback.is_none() || found != TypeId::INVALID {
                fallback = Some(rejected);
            }
        }
        fallback
    }

    /// A known result can settle the scope before any operand is checked.
    #[inline(always)]
    pub(crate) fn check_operands(
        &mut self,
        target: Target<'_>,
        result: impl FnOnce(&Checker<'_, '_>) -> Option<PartialType>,
        check: impl FnOnce(&mut Self) -> Expr,
    ) -> Result<Expr, PartialType> {
        let Target::Unplaced {
            mixed,
            independent_type,
            ..
        } = target
        else {
            return Ok(check(self));
        };
        let Some(input) = result(self.checker) else {
            return Ok(check(self));
        };
        // An unsettled width still rules out a boolean slot for arithmetic.
        // After an operand error, trust only an established result type.
        let check = |builder: &mut Self| {
            let value = if input.depends_on_operands() {
                match builder.check_for_evaluation(check) {
                    Ok(value) if matches!(value.ty, TypeId::INVALID | TypeId::UNDECIDED) => {
                        *independent_type = Some(input);
                        return value;
                    }
                    Ok(value) | Err(value) => value,
                }
            } else {
                check(builder)
            };
            *independent_type = Some(PartialType::Typed(value.ty));
            value
        };
        if let Some(slots) = mixed
            && self.checker.argument_requires_constant(input, slots)?
        {
            return Ok(self.check_in_constant(check));
        }
        Ok(check(self))
    }

    /// An argument and each of its branches can establish a type before
    /// the surrounding call tells us how to check the value.
    pub(crate) fn check_partial(
        &mut self,
        written: Id<ast::Expr>,
        width: TypeContext<'_>,
        mixed: Option<&[(ParameterKind, Option<TypeId>)]>,
        accepts_type: bool,
        steps: &mut Vec<DeferredStep>,
        saved_names: &mut usize,
    ) -> (PartialType, Option<Expr>) {
        let mut independent_type = None;
        let context = Target::Unplaced {
            width,
            mixed,
            accepts_type,
            independent_type: &mut independent_type,
            steps,
            saved_names,
        };
        match self.check_with_target(written, context) {
            Ok(value) => {
                let input = match independent_type {
                    Some(input) => input,
                    None if value.ty.gives_no_value() => PartialType::Typed(TypeId::INVALID),
                    None => PartialType::Typed(value.ty),
                };
                (input, Some(value))
            }
            Err(input) => (input, None),
        }
    }

    /// With no width yet, let the ordinary branch checker keep the types
    /// established by the operand itself. That is a lower bound for placement,
    /// never a width at which it is safe to evaluate the operation.
    pub(crate) fn check_numeric_operand(
        &mut self,
        written: Id<ast::Expr>,
        hint: TypeContext<'_>,
    ) -> Expr {
        if matches!(hint, TypeContext::Infer(_) | TypeContext::Exact(_)) {
            return self.check_expr(written, hint);
        }
        let tree = &self.checker.module().ast;
        let source = super::value_source(tree, written);
        if source != written && super::unsuffixed_literal(tree, source).is_some()
            || hint.has_alternatives() && self.leading_number(source).is_some()
        {
            return self.check_expr(source, hint);
        }
        let mut steps = Vec::new();
        let mut saved_names = self.names.len();
        let (input, value) =
            self.check_partial(written, hint, None, false, &mut steps, &mut saved_names);
        let types = &self.checker.tables.types;
        let shared = match hint {
            TypeContext::Pending(pending) if !steps.is_empty() => {
                pending.common_width(types).filter(|&ty| {
                    DeferredStep::values(&steps).any(|(_, part, _)| part.takes_type(&types[ty]))
                })
            }
            _ => None,
        };
        let (value, minimum) = match value {
            Some(value) if steps.is_empty() => return self.value_or_exit(written, value),
            Some(value) => {
                self.finish_branches(value, &steps, shared.map_or(hint, TypeContext::Exact))
            }
            None => (self.check_expr(written, hint), None),
        };
        // In `1 + if ok { 2 } else { true }` no common type survives. Only then
        // look for an offending leaf. Otherwise the operator checks the result.
        let types = &self.checker.tables.types;
        if shared.is_none() && minimum.is_none() && hint.requires_number(self.checker) {
            let non_numeric = |part| match part {
                PartialType::None => true,
                PartialType::Typed(ty) => ty != TypeId::INVALID && !types[ty].can_be_number(),
                _ => false,
            };
            if let Some((at, part, _)) =
                self.rejected_value(written, input, &value, &steps, non_numeric)
            {
                let found = if let PartialType::Typed(ty) = part {
                    self.checker.type_text(ty)
                } else {
                    "none".to_owned()
                };
                let message = format!("mismatched types: expected a number, found `{found}`");
                let span = self.checker.module().ast.exprs.span(at);
                self.checker
                    .error(diagnostics::TYPE_MISMATCH, message, span);
            }
        }
        if steps.is_empty() || value.ty.gives_no_value() {
            return self.value_or_exit(written, value);
        }
        let result = self
            .body
            .add(value, self.checker.module().ast.exprs.span(written));
        let width = match minimum {
            Some(PartialType::Typed(ty)) => ty,
            Some(input @ PartialType::Number { .. }) => hint
                .fixed_number(self.checker, input)
                .unwrap_or(TypeId::UNDECIDED),
            Some(_) => TypeId::INVALID,
            None => shared.unwrap_or(TypeId::INVALID),
        };
        self.body.failed_expr(width, &[result.into()])
    }

    /// Given `fn take(a: u8, b: u16)`, `take(255 + 1)` leaves the width open.
    /// Wait to evaluate the sum because it wraps to `0` for `a` but gives `256` for `b`.
    pub(crate) fn provisional_width(
        &self,
        written: Id<ast::Expr>,
        checked: &Expr,
        hint: TypeContext<'_>,
    ) -> bool {
        // A deferred branch can already have a fixed, nonnumeric type.
        // For `(if b { p } else { p }) + 1`, a pointer requires a usize offset.
        self.unknown_part(hint.target()).is_some()
            && (checked.is_invalid() || self.leading_number(written).is_some())
            && (checked.ty == TypeId::INVALID
                || self.checker.tables.types[checked.ty].can_be_number())
    }

    /// A provisional number can take the other operand's type. Never fold
    /// using a width that the eventual target might change.
    pub(crate) fn check_peer(
        &mut self,
        first: Id<ast::Expr>,
        ty: TypeId,
        other: Id<ast::Expr>,
        checked: Expr,
    ) -> (Expr, TypeId) {
        let found = checked.ty;
        if found == TypeId::INVALID || found == ty {
            return (checked, ty);
        }
        let types = &self.checker.tables.types;
        // A conversion to a provisional width would hide a computed zero divisor.
        if ty == TypeId::UNDECIDED && types[found].can_be_integer()
            || found == TypeId::UNDECIDED && types[ty].can_be_integer()
        {
            return (checked, found);
        }
        let tree = &self.checker.module().ast;
        let takes = |written, current, target| {
            matches!(current, TypeId::I32 | TypeId::F64)
                && self
                    .leading_number(written)
                    .is_some_and(|number| number.fits(self.checker, target))
        };
        if takes(other, found, ty) {
            if let ExprKind::Constant(value) = &checked.kind
                && let Some(value) = conversions::exact_integer(value, &types[found], &types[ty])
            {
                return (
                    Expr {
                        ty,
                        kind: ExprKind::Constant(value),
                    },
                    ty,
                );
            }
            let value = self.body.add(checked, tree.exprs.span(other));
            return (self.body.failed_expr(ty, &[value.into()]), ty);
        }
        if takes(first, ty, found) {
            return (checked, found);
        }
        match (types.identity(ty), types.identity(found)) {
            (Type::Integer(_), Type::Integer(_)) | (Type::Float(_), Type::Float(_)) => {}
            _ => return (checked, ty),
        }
        match self.convert_implicitly(checked, tree.exprs.span(other), ty) {
            Ok(value) => (value, ty),
            Err((value, _)) if PartialType::Typed(ty).fits(self.checker, found) => (value, found),
            Err((value, _)) => (value, TypeId::INVALID), // a wider type may hold both
        }
    }
}
