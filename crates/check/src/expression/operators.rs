//! Checking operators: number literals, `as`, unary and binary operators,
//! folded when their operands are constants.

use std::cell::RefCell;
use std::fmt;

use arena::Id;
use bigint::Limbs;
use diagnostics::Diagnostic;
use diagnostics::fix::Confidence;
use diagnostics::fix::Fix;
use mir::constant;
use model::editor_facts::FactKind;
use model::semantic_types::{Conversion, Float, Type, TypeId, Types};
use model::thir::{Expr, ExprKind};
use rustc_hash::FxHashMap;
use source::Span;
use tree::ast;
use tree::operators::{BinaryOp, UnaryOp};

use super::expected::{PartialType, Target, TypeContext};
use super::literals;
use crate::Checker;
use crate::builder;
use crate::fold::conversions;
use crate::fold::operators;
use crate::statement;

pub(crate) struct PendingOperators<'a> {
    types: &'a [Option<TypeId>],
    checks: &'a RefCell<Vec<(BinaryOp, Id<Expr>)>>,
    outer: Option<&'a PartialType>,
}

/// Collect width-dependent checks while the operand types are unsettled.
pub(crate) fn with_pending<T>(
    types: &[Option<TypeId>],
    checks: &mut Vec<(BinaryOp, Id<Expr>)>,
    check: impl FnOnce(TypeContext<'_>) -> T,
) -> T {
    let recorded = RefCell::new(std::mem::take(checks));
    let pending = PendingOperators {
        types,
        checks: &recorded,
        outer: None,
    };
    let result = check(TypeContext::Pending(&pending));
    *checks = recorded.into_inner();
    result
}

/// Scratch space for one incomplete argument. A nested divisor may have a
/// different value at each width. Recomputing it at every division is quadratic.
#[derive(Default)]
pub(crate) struct CandidateTypes {
    pub(crate) types: Vec<TypeId>,
    divisors: RefCell<FxHashMap<(usize, TypeId), Option<constant::Value>>>,
}

impl CandidateTypes {
    pub(crate) fn reset(&mut self) -> &mut Vec<TypeId> {
        self.divisors.get_mut().clear();
        self.types.clear();
        &mut self.types
    }

    /// In `(u8, ?u8, u16, u16)` all four positions matter for placement,
    /// but a divisor only needs evaluation at u8 and u16.
    pub(crate) fn for_literals(&mut self, types: &Types) -> TypeContext<'_> {
        for ty in &mut self.types {
            *ty = types.real(literals::literal_target(types, *ty));
        }
        self.types.sort_unstable();
        self.types.dedup();
        TypeContext::Candidates(self)
    }
}

impl PendingOperators<'_> {
    fn types(&self) -> impl Iterator<Item = TypeId> {
        self.types.iter().flatten().copied()
    }

    pub(super) fn common_width(&self, types: &Types) -> Option<TypeId> {
        let mut widths = self.types().map(|ty| literals::literal_target(types, ty));
        let first = widths.next()?;
        widths
            .try_fold(first, |a, b| types.common_spelling(a, b))
            .filter(|&ty| types[ty].is_number())
    }
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// The number literal at `number`, or its negation written at `negated`
    /// (`-128`, which fits `i8` where `128` does not). It takes its suffix's
    /// type, else the type `expected` if it can (`takes_type`), else `i32` or
    /// `f64`. Its type is recorded even when its value does not fit.
    pub(super) fn check_number(
        &mut self,
        number: Span,
        negated: Option<Span>,
        expected: TypeContext<'_>,
    ) -> Expr {
        let tree = &self.checker.module().ast;
        let literal = literal::numeric::split(tree.file.slice(number));
        let types = &mut self.checker.tables.types;
        let allowed = PartialType::number(literal);
        let ty = if literal.suffix.is_empty() {
            match expected.target() {
                Some(ty) if allowed.takes_type(&types[ty]) => ty,
                _ if literal.is_float() => TypeId::F64,
                _ => TypeId::I32,
            }
        } else if let Some(ty) = types.builtin(literal.suffix) {
            if literal.is_float() && matches!(types[ty], Type::Integer(_)) {
                let message = format!(
                    "integer suffix {} cannot be used on a float literal",
                    literal.suffix
                );
                self.checker
                    .error(diagnostics::INVALID_NUMBER_SUFFIX, message, number);
                return Expr::INVALID;
            }
            ty
        } else {
            let message = format!("unsupported numeric literal suffix `{}`", literal.suffix);
            self.checker
                .error(diagnostics::INVALID_NUMBER_SUFFIX, message, number);
            return Expr::INVALID;
        };
        self.checker.record(number, FactKind::Literal(ty));
        let negative = negated.is_some();
        let types = &self.checker.tables.types;
        // Each integer width tests the same digits. Floats need rounding
        // from source at the target precision.
        let mut digits = None;
        let mut value_at = |target: &Type| match *target {
            Type::Integer(integer) => {
                let magnitude = digits.get_or_insert_with(|| literal.integer_value());
                integer.fits(magnitude, negative).then(|| {
                    let value = Limbs::new(integer.bits, magnitude);
                    constant::Value::Integer(if negative {
                        bigint::negate(integer.bits, &value)
                    } else {
                        value
                    })
                })
            }
            Type::Float(float) => float_value(&literal, negative, float),
            _ => unreachable!("a number literal's type is a number type"),
        };
        let value = value_at(&types[ty]);
        let written = negated.unwrap_or(number);
        let rejected = literal.suffix.is_empty()
            && expected.all_numbers(types, |to| {
                if to == ty {
                    return value.is_none();
                }
                allowed.takes_type(&types[to]) && value_at(&types[to]).is_none()
            });
        let target = if rejected {
            "any matching parameter type".to_owned()
        } else if let Some(value) = value {
            return Expr {
                ty,
                kind: ExprKind::Constant(value),
            };
        } else if literal.suffix.is_empty()
            && let Some(ty) = expected.target()
            && types[ty].is_decided_per_copy()
        {
            return Expr {
                ty,
                kind: ExprKind::Undecided,
            };
        } else if expected.target() == Some(TypeId::INVALID) && literal.suffix.is_empty() {
            // Only the provisional width failed. A wider target may work.
            return self.body.failed_expr(ty, &[]);
        } else {
            format!("`{}`", self.checker.type_text(ty))
        };
        let message = format!(
            "literal `{}` does not fit {target}",
            tree.file.slice(written)
        );
        self.checker
            .error(diagnostics::INVALID_NUMBER, message, written);
        Expr::INVALID
    }

    /// In `(1 << 8) as f64`, the cast converts the result. Its type can
    /// guide the operands only if the operation supports that type.
    pub(super) fn check_operator(
        &mut self,
        context: Target<'_>,
        input: PartialType,
        hint: TypeContext<'_>,
        span: Span,
        check: impl FnOnce(&mut Self, TypeContext<'_>) -> Expr,
    ) -> Result<Expr, PartialType> {
        let types = &self.checker.tables.types;
        // When several widths remain, only report a requirement they share.
        let needs_float = hint.all_numbers(types, |ty| {
            matches!(types[ty], Type::Float(_)) && !input.fits(self.checker, ty)
        });
        let outer;
        let expected = match hint {
            TypeContext::Exact(ty) if !input.fits(self.checker, ty) => TypeContext::Infer(None),
            _ if needs_float => TypeContext::Infer(None),
            // In `p + (1 * n)`, only the sum has to fit the parameter.
            TypeContext::Pending(pending) if pending.outer.is_none() => {
                outer = PendingOperators {
                    outer: Some(&input),
                    ..*pending
                };
                TypeContext::Pending(&outer)
            }
            _ => hint,
        };
        let value = self.check_operands(context, input, |builder| check(builder, expected))?;
        if needs_float && !value.is_invalid() {
            let found = self.checker.type_text(value.ty);
            let message =
                format!("mismatched types: expected a floating-point value, found `{found}`");
            self.checker
                .error(diagnostics::TYPE_MISMATCH, message, span);
            return Ok(Expr::INVALID);
        }
        Ok(value)
    }

    /// A known result can settle the scope before any operand is checked.
    #[inline(always)]
    fn check_operands(
        &mut self,
        target: Target<'_>,
        input: PartialType,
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
        if let Some(arg) = mixed
            && (arg.requires_constant)(self.checker, input).ok_or(input)?
        {
            return Ok(self.check_in_constant(check));
        }
        Ok(check(self))
    }

    /// `op operand`, written at `span`.
    pub(super) fn check_unary(
        &mut self,
        op: UnaryOp,
        operand: Id<ast::Expr>,
        span: Span,
        expected: TypeContext<'_>,
    ) -> Expr {
        let tree = &self.checker.module().ast;
        let operand_span = tree.exprs.span(operand);
        // Only a literal right after `-` is a negative literal: `-(128)`
        // negates `128`, which does not fit `i8`.
        if op == UnaryOp::Negate && matches!(tree.exprs[operand], ast::Expr::Number) {
            return self.check_number(operand_span, Some(span), expected);
        }
        let expected = match op {
            UnaryOp::LogicalNot => TypeContext::Exact(TypeId::BOOL),
            _ => expected,
        };
        let checked = self.check_numeric_operand(operand, expected);
        if checked.is_invalid() {
            let ty = checked.ty;
            let operand = self.body.add(checked, operand_span);
            return self.body.failed_expr(ty, &[operand.into()]);
        }
        let types = &self.checker.tables.types;
        let ty = &types[checked.ty];
        let fits = |types: &Types, ty: TypeId| unary_takes(types, op, ty);
        // On a type each copy decides, each copy decides whether it applies.
        if !ty.is_decided_per_copy() && !fits(types, checked.ty) {
            let diagnostic = self.invalid_operand(op.symbol(), checked.ty, operand, span, fits);
            self.checker.report(diagnostic);
            return Expr::INVALID;
        }
        let result = if op == UnaryOp::LogicalNot && ty.is_decided_per_copy() {
            TypeId::BOOL
        } else if expected.has_alternatives()
            && ty.can_be_integer()
            && self.provisional_width(operand, &checked, expected)
        {
            TypeId::UNDECIDED
        } else {
            checked.ty
        };
        let kind = match checked.kind {
            ExprKind::Constant(constant) if result != TypeId::UNDECIDED => {
                ExprKind::Constant(operators::unary(op, ty, &constant))
            }
            _ => ExprKind::Unary {
                op,
                value: self.body.add(checked, operand_span),
            },
        };
        Expr { ty: result, kind }
    }

    /// `left op right`, with `op` written at `op_span`. The operation has the left
    /// operand's type, and the right operand is converted to it, except that a
    /// shift count keeps its own integer type. The left operand takes the type
    /// the whole expression is expected to have, unless the operator gives a
    /// `bool` from other types (`==`, `<`), and the right operand takes the
    /// left one's. In `a && b` or `a || b` both operands must be boolean.
    pub(super) fn check_binary(
        &mut self,
        written: Id<ast::Expr>,
        op: BinaryOp,
        op_span: Span,
        operands: (Id<ast::Expr>, Id<ast::Expr>),
        expected: TypeContext<'_>,
        placing: bool,
    ) -> Expr {
        let tree = &self.checker.module().ast;
        let (mut left_operand, mut right_operand) = operands;
        let comparison = op.compares();
        let equality = op.tests_equality();
        // `none` takes its type from the other operand, so `none == p` is
        // checked as `p == none`: the same result, and `none` does nothing.
        if equality
            && matches!(tree.exprs[left_operand], ast::Expr::None)
            && !matches!(tree.exprs[right_operand], ast::Expr::None)
        {
            std::mem::swap(&mut left_operand, &mut right_operand);
        }
        let left_span = tree.exprs.span(left_operand);
        let right_span = tree.exprs.span(right_operand);
        let stop = op.short_circuit_value();
        let expected = if comparison {
            TypeContext::Infer(None)
        } else if stop.is_some() {
            TypeContext::Exact(TypeId::BOOL)
        } else {
            expected
        };
        let left = self.check_numeric_operand(left_operand, expected);
        let open = self.provisional_width(left_operand, &left, expected);
        // A deferred block can fix its peer's type without being ready for evaluation.
        let right_hint = (open || matches!(expected, TypeContext::Infer(_)))
            .then_some(expected)
            .filter(|hint| {
                !left.is_invalid()
                    || hint
                        .fixed_number(self.checker, PartialType::Typed(left.ty))
                        .is_none()
            });
        // Comparing with `none` reads only whether a value is held, so the
        // inner type needs no `==`.
        if equality
            && matches!(
                self.checker.module().ast.exprs[right_operand],
                ast::Expr::None
            )
            && matches!(self.checker.tables.types[left.ty], Type::Optional { .. })
        {
            let case = if op == BinaryOp::EqualTo {
                model::layout::OPTIONAL_NONE
            } else {
                model::layout::OPTIONAL_HOLDS
            };
            return Expr {
                ty: TypeId::BOOL,
                kind: ExprKind::IsCase {
                    value: self.body.add(left, left_span),
                    case,
                },
            };
        }
        // In a constant's value, `false && x` and `true || x` are the left
        // operand: `x` is checked but, as when the program runs, not run.
        let skips_right = !matches!(self.evaluation, builder::Evaluation::Runtime)
            && matches!(&left.kind, ExprKind::Constant(constant::Value::Bool(value)) if stop == Some(*value));
        let outer = skips_right
            .then(|| std::mem::replace(&mut self.evaluation, builder::Evaluation::Runtime));
        let right = self.check_binary_right(
            op,
            left.ty,
            left_operand,
            right_operand,
            op_span,
            None,
            right_hint.map(|hint| (written, hint, placing)),
        );
        if let Some(outer) = outer {
            self.evaluation = outer;
        }
        // Even a failed operation can have operands with independent effects.
        let (mut right, mut ty) = match right {
            Err(right) => (right, TypeId::INVALID),
            Ok(right) if comparison => (right, TypeId::BOOL),
            Ok(right) if stop.is_some() => {
                let ty = statement::choice_type(left.ty, right.ty);
                (right, ty)
            }
            Ok(right) if open && !op.shifts() => {
                // In `bad + 0`, the default i32 of 0 cannot establish the result type.
                let ty = if matches!(left.ty, TypeId::INVALID | TypeId::UNDECIDED)
                    && self.leading_number(right_operand).is_some()
                {
                    left.ty
                } else {
                    right.ty
                };
                (right, ty)
            }
            Ok(right) => (right, left.ty),
        };
        if skips_right && ty == left.ty {
            return left;
        }
        if !open
            && ty != TypeId::INVALID
            && let Some(kind) = self.fold_binary(op, &left, &right)
        {
            return Expr { ty, kind };
        }
        let pending = if open
            && let TypeContext::Pending(pending) = expected
            && (ty != TypeId::INVALID || left.ty == TypeId::INVALID && op.can_trap())
            && (matches!(right.kind, ExprKind::Constant(constant::Value::Integer(_)))
                || right.ty == TypeId::UNDECIDED)
        {
            // A typed constant needs an implicit conversion. Even when its value
            // fits in u8, `1i32` cannot replace an unsuffixed `1`.
            let typed = !op.shifts() && !self.provisional_width(right_operand, &right, expected);
            if typed {
                right = self.require(right, right_operand, TypeId::UNDECIDED);
            }
            (typed || op.can_trap()).then_some(pending.checks)
        } else {
            None
        };
        let left_id = self.body.add(left, left_span);
        let right_id = self.body.add(right, right_span);
        if let Some(checks) = pending {
            checks.borrow_mut().push((op, right_id));
        }
        if open {
            // Placement needs a lower bound. Nested arithmetic must wait for its actual width.
            let usable = |id| {
                let value = &self.body.exprs[id];
                !value.is_invalid()
                    && (value.ty == TypeId::UNDECIDED
                        || matches!(value.kind, ExprKind::Constant(constant::Value::Integer(_))))
            };
            if placing
                || !expected.has_alternatives()
                || ty == TypeId::INVALID
                || !usable(left_id)
                || !usable(right_id)
            {
                return self
                    .body
                    .failed_expr(ty, &[left_id.into(), right_id.into()]);
            }
            ty = TypeId::UNDECIDED;
        }
        Expr {
            ty,
            kind: ExprKind::Binary {
                op,
                left: left_id,
                right: right_id,
            },
        }
    }

    /// Only steps and divisors need an answer before placement. Keep a common
    /// result in the default literal type so an outer operation can reuse it.
    pub(crate) fn common_integer(&self, expr: &Expr, hint: TypeContext<'_>) -> Option<Expr> {
        let TypeContext::Candidates(choices) = hint else {
            return None;
        };
        if expr.ty != TypeId::UNDECIDED {
            return None;
        }
        let types = &self.checker.tables.types;
        let mut divisors = choices.divisors.borrow_mut();
        let mut common = None;
        for &ty in &choices.types {
            let value = operators::integer_at(types, &self.body.exprs, expr, ty, &mut divisors)?;
            let value = conversions::exact_integer(&value, &types[ty], &types[TypeId::I32])?;
            if common.as_ref().is_some_and(|prior| *prior != value) {
                return None;
            }
            common = Some(value);
        }
        Some(Expr {
            ty: TypeId::I32,
            kind: ExprKind::Constant(common?),
        })
    }

    /// Value patterns and written operators must agree, including for `-0.0 == 0.0`.
    pub(crate) fn fold_binary(&self, op: BinaryOp, left: &Expr, right: &Expr) -> Option<ExprKind> {
        let (ExprKind::Constant(a), ExprKind::Constant(b)) = (&left.kind, &right.kind) else {
            return None;
        };
        // An offset of `none` is an address. Comparisons through references
        // or by parts need the same element operations as at run time.
        let types = &self.checker.tables.types;
        if matches!((op, a), (BinaryOp::Add, constant::Value::Null))
            || !types[left.ty].compares_held()
        {
            return None;
        }
        let value = operators::binary(op, &types[left.ty], a, &types[right.ty], b)
            .expect("known traps were reported before folding");
        Some(ExprKind::Constant(value))
    }

    /// Validates `op` and converts its right operand for a checked left type.
    /// On failure keep the checked operand for recovery, without applying `op`.
    /// Only `op=` supplies a write path. Both that path and the reference
    /// itself must allow writes before we suggest `.*`.
    #[expect(
        clippy::too_many_arguments,
        reason = "left type, its certainty and the written operands"
    )]
    pub(crate) fn check_binary_right(
        &mut self,
        op: BinaryOp,
        mut left: TypeId,
        left_operand: Id<ast::Expr>,
        right_operand: Id<ast::Expr>,
        op_span: Span,
        write_path: Option<bool>,
        operation: Option<(Id<ast::Expr>, TypeContext<'_>, bool)>,
    ) -> Result<Expr, Expr> {
        // Only an inferred result can change type with a suffix on the left.
        // A required type (`let x: f32 = 1 + n`) needs the right operand converted.
        let inferred = matches!(operation, Some((_, TypeContext::Infer(_), _)));
        let operation = operation.filter(|_| !inferred);
        let mut open = operation.map(|(_, hint, _)| hint);
        let left_span = self.checker.module().ast.exprs.span(left_operand);
        let shift = op.shifts();
        let types = &self.checker.tables.types;
        // An error on the left can leave the width open but still require a number on the right.
        if left == TypeId::INVALID
            && open.is_some_and(|hint| shift || hint.requires_number(self.checker))
        {
            left = TypeId::UNDECIDED;
        }
        let mut problem = unsupported_part(types, op, left);
        // `==` compares two values of one type, so its right operand is
        // matched to the left one even when that type does not define `==`,
        // but has values. Matching another operator's to a left one it
        // rejects would blame the right one.
        let equality = op.tests_equality();
        let right_is_none = matches!(
            self.checker.module().ast.exprs[right_operand],
            ast::Expr::None
        );
        let mut right = if equality && problem.is_some() && right_is_none {
            // `none` holds nothing to check: the left operand's error is the
            // one mistake.
            Expr::INVALID
        } else if shift || problem.is_some() && (!equality || left.gives_no_value()) {
            // Beside a left operand of no known type, the right one's is
            // not known either: a `none` there needs none.
            let hint = if left == TypeId::INVALID {
                open.unwrap_or(TypeContext::Exact(TypeId::INVALID))
            } else {
                TypeContext::Infer(None)
            };
            self.check_expr(right_operand, hint)
        } else if op.short_circuit_value().is_some() {
            // It runs only when the left one does not decide: a way of a
            // choice, as an `if`'s.
            self.check_way(right_operand, &mut TypeContext::Exact(left))
        } else {
            let (checked, right_type) = if let Some((written, hint, placing)) = operation {
                // In `t + (1 * 1.5)`, T determines the product's width at
                // instantiation. The right operand still has to be a number.
                let right_hint = if left != TypeId::UNDECIDED && types.is_open(left) {
                    TypeContext::Unknown
                } else {
                    hint
                };
                let checked = self.check_numeric_operand(right_operand, right_hint);
                // Placement checks the result of `1 + x`. In `(if b { 1 } else { 2 }) + 1.5`
                // the width is still open, so check the operands before losing their types.
                let widths = if placing
                    && matches!(hint, TypeContext::Pending(_))
                    && left != TypeId::UNDECIDED
                    && checked.ty != TypeId::UNDECIDED
                {
                    TypeContext::Unknown
                } else {
                    hint
                };
                // A typed divisor can settle placement even when it is zero.
                open = Some(widths);
                let Some(input) = self.accepted_number(right_operand, &checked, widths) else {
                    let span = self.checker.module().ast.exprs.span(right_operand);
                    self.rejected_operand(op, checked.ty, span);
                    return Err(checked);
                };
                if widths.has_alternatives()
                    && !self.shared_number(
                        written,
                        (left_operand, right_operand),
                        left,
                        input,
                        widths,
                    )
                {
                    let message = format!(
                        "no matching type accepts both operands of `{}`",
                        op.symbol()
                    );
                    self.checker
                        .error(diagnostics::TYPE_MISMATCH, message, op_span);
                    return Err(checked);
                }
                let (checked, shared) = self.check_peer(left_operand, left, right_operand, checked);
                if shared != left {
                    left = shared;
                    problem = unsupported_part(&self.checker.tables.types, op, left);
                }
                (checked, shared)
            } else {
                let target = right_target(&self.checker.tables.types, op, left);
                (self.check_expr(right_operand, Some(target)), target)
            };
            let span = self.checker.module().ast.exprs.span(right_operand);
            match self.convert_implicitly(checked, span, right_type) {
                Ok(right) => right,
                Err((right, conversion)) => {
                    let found = right.ty;
                    let mut mismatch = self.coercion_error(right_operand, found, right_type);
                    let checker = &self.checker;
                    let tree = &checker.module().ast;
                    if inferred
                        && super::unsuffixed_literal(tree, left_operand).is_some_and(|literal| {
                            PartialType::number(literal)
                                .takes_type(checker.tables.types.identity(found))
                        })
                        && unsupported_part(&checker.tables.types, op, found).is_none()
                        && self
                            .trap_message(op, &right, TypeContext::Exact(found))
                            .is_none()
                    {
                        // The suffix names the type itself, not an alias.
                        let literal = tree.file.slice(left_span);
                        let found = checker.type_text(checker.tables.types.real(found));
                        let help =
                            format!("write `{literal}{found}` to give the left literal that type");
                        let edit = Fix::insert(checker.current_declaration(), left_span.end, found);
                        mismatch = mismatch.fix(help, vec![edit], Confidence::Manual);
                    } else {
                        let traps = match conversion {
                            Conversion::NeedsCast(cast) => {
                                self.cast_traps(op, &right, right_type, cast)
                            }
                            Conversion::Retype => self
                                .trap_message(op, &right, TypeContext::Exact(right_type))
                                .is_some(),
                            _ => false,
                        };
                        if !traps {
                            mismatch =
                                self.help_cast(mismatch, right_operand, conversion, right_type);
                        }
                    }
                    self.checker.report(mismatch);
                    Expr::INVALID
                }
            }
        };
        if left == TypeId::INVALID {
            return Err(right);
        }
        // An error in the right operand does not make the left one fit.
        if let Some(part) = problem {
            let declaration = self.checker.current_declaration();
            let accepts = |types: &Types, ty| {
                write_path.is_none_or(|writable| writable && self.writes_through(left))
                    && unsupported_part(types, op, ty).is_none()
                    && self.right_fits(op, ty, right_operand, &right)
            };
            let mut diagnostic = self
                .invalid_operand(op.symbol(), left, left_operand, op_span, accepts)
                .label(declaration, left_span, "");
            if equality {
                diagnostic = self.explain_uncompared(diagnostic, part);
            }
            self.checker.report(diagnostic);
            return Err(right);
        }
        if right.ty == TypeId::INVALID {
            return Err(right);
        }
        let right_span = self.checker.module().ast.exprs.span(right_operand);
        let types = &self.checker.tables.types;
        if shift && unsupported_part(types, op, right.ty).is_some() {
            let count = self.checker.type_text(right.ty);
            let message = format!("a shift count must be an integer, found `{count}`");
            let diagnostic = self.type_error(
                diagnostics::INVALID_OPERATION,
                message,
                right_span,
                right_operand,
                right.ty,
                |ty| !types.is_open(ty) && unsupported_part(types, op, ty).is_none(),
            );
            self.checker.report(diagnostic);
            return Err(right);
        }
        if !op.can_trap() {
            return Ok(right);
        }
        if !shift && let Some(hint) = open {
            right = self.common_integer(&right, hint).unwrap_or(right);
        }
        if let Some(message) =
            self.trap_message(op, &right, open.unwrap_or(TypeContext::Exact(left)))
        {
            self.checker
                .error(diagnostics::INVALID_OPERATION, message, right_span);
            return Err(right);
        }
        Ok(right)
    }

    pub(crate) fn check_pending_operators(
        &mut self,
        checks: Vec<(BinaryOp, Id<Expr>)>,
        hint: TypeContext<'_>,
        argument_rejected: bool,
    ) {
        if checks.is_empty() {
            return;
        }
        let mut single = CandidateTypes::default();
        let widths = match hint {
            TypeContext::Exact(ty) => {
                single.types.push(ty);
                single.for_literals(&self.checker.tables.types)
            }
            TypeContext::Candidates(_) => hint,
            _ => return,
        };
        for (op, right) in checks {
            let operand = &self.body.exprs[right];
            // Placement already checks a rejected argument's type. Other
            // operands can still fail independently, even in another branch.
            if !argument_rejected
                && let ExprKind::Convert(id) = operand.kind
                && operand.ty == TypeId::UNDECIDED
                && self.rejects_width(PartialType::Typed(self.body.exprs[id].ty), widths)
            {
                self.rejected_operand(op, self.body.exprs[id].ty, self.body.exprs.span(right));
                continue;
            }
            if !op.can_trap() {
                continue;
            }
            let computed = self.common_integer(operand, widths);
            if let Some(message) =
                self.trap_message(op, computed.as_ref().unwrap_or(operand), widths)
            {
                let span = self.body.exprs.span(right);
                self.checker
                    .error(diagnostics::INVALID_OPERATION, message, span);
            }
        }
    }

    fn rejected_operand(&mut self, op: BinaryOp, ty: TypeId, span: Span) {
        let op = op.symbol();
        let message = if ty == TypeId::UNDECIDED {
            format!("no matching type accepts the right operand of `{op}`")
        } else {
            let found = self.checker.type_text(ty);
            format!("no matching type accepts `{found}` as the right operand of `{op}`")
        };
        self.checker
            .error(diagnostics::TYPE_MISMATCH, message, span);
    }

    fn trap_message(&self, op: BinaryOp, right: &Expr, hint: TypeContext<'_>) -> Option<String> {
        let ExprKind::Constant(value) = &right.kind else {
            return None;
        };
        let types = &self.checker.tables.types;
        let trap = |ty| operators::known_trap(op, &types[ty], &types[right.ty], || value);
        match hint {
            TypeContext::Exact(ty) => trap(ty),
            _ if op.shifts() => hint
                .all_numbers(types, |ty| trap(ty).is_some())
                .then(|| "shift count is out of range for all matching types".to_owned()),
            _ if hint
                .only_numeric_targets(self.checker, |ty| matches!(types[ty], Type::Integer(_))) =>
            {
                trap(right.ty)
            }
            _ => None,
        }
    }

    /// A typed operand must convert. An unsuffixed number can take the target type directly.
    pub(crate) fn accepted_number(
        &self,
        written: Id<ast::Expr>,
        checked: &Expr,
        hint: TypeContext<'_>,
    ) -> Option<PartialType> {
        let typed = PartialType::Typed(checked.ty);
        if checked.ty == TypeId::INVALID {
            return Some(typed);
        }
        if !self.checker.tables.types[checked.ty].can_be_number() {
            return None;
        }
        if !hint.has_alternatives() {
            return Some(typed);
        }
        let input = self.leading_number(written).unwrap_or(typed);
        (!self.rejects_width(input, hint)).then_some(input)
    }

    /// In `(1 + 1u8) + x` the inner sum still needs an integer even when
    /// we cannot choose its width yet. Never fold at this minimum.
    fn shared_number(
        &mut self,
        written: Id<ast::Expr>,
        (left, other): (Id<ast::Expr>, Id<ast::Expr>),
        ty: TypeId,
        right: PartialType,
        hint: TypeContext<'_>,
    ) -> bool {
        let Some(first) = self.leading_number(left) else {
            return true;
        };
        if right == PartialType::Typed(TypeId::UNDECIDED) {
            return !self.rejects_width(first, hint);
        }
        if let Some(common) = first.common(self.checker, right) {
            if !matches!(
                common,
                PartialType::Number {
                    integer: true,
                    float: true
                }
            ) {
                self.leading_numbers
                    .get_mut()
                    .insert(written.index(), Some(common));
            }
            return true;
        }
        // Leave a fixed pair to ordinary conversion. Otherwise both sides
        // may still widen to a third type, e.g. u16 and i16 to i32.
        matches!(hint, TypeContext::Candidates(_))
            && first == PartialType::Typed(ty)
            && self.leading_number(other).is_none()
            || !hint.only_numeric_targets(self.checker, |ty| {
                !first.fits(self.checker, ty) || !right.fits(self.checker, ty)
            })
    }

    fn rejects_width(&self, input: PartialType, hint: TypeContext<'_>) -> bool {
        hint.only_numeric_targets(self.checker, |ty| !input.fits(self.checker, ty))
    }

    /// Would the already checked right operand work after adding `.*` on
    /// the left? A literal may now have a different expected type.
    fn right_fits(&self, op: BinaryOp, left: TypeId, written: Id<ast::Expr>, right: &Expr) -> bool {
        let types = &self.checker.tables.types;
        if right.is_invalid() || types.is_open(right.ty) {
            return false;
        }
        let value = match &right.kind {
            ExprKind::Constant(value) => Some(value),
            _ => None,
        };
        let safe = |ty: TypeId| {
            value
                .is_none_or(|v| operators::known_trap(op, &types[left], &types[ty], || v).is_none())
        };
        if op.shifts() {
            return unsupported_part(types, op, right.ty).is_none() && safe(right.ty);
        }
        let target = right_target(types, op, left);
        let cast = match types.direct_conversion(right.ty, target) {
            Conversion::Same => return safe(target),
            Conversion::Implicit(cast) => cast,
            Conversion::NeedsCast(cast) if self.literal_fits(written, right, target) => cast,
            Conversion::NeedsCast(_)
            | Conversion::Reborrow
            | Conversion::ToInterface
            | Conversion::Retype
            | Conversion::Refused
            | Conversion::Undecided => return false,
        };
        !self.cast_traps(op, right, target, cast)
    }

    /// `0.1 as i32` makes a zero divisor even though `0.1` is nonzero.
    fn cast_traps(&self, op: BinaryOp, right: &Expr, target: TypeId, cast: mir::Cast) -> bool {
        let ExprKind::Constant(value) = &right.kind else {
            return false;
        };
        let types = &self.checker.tables.types;
        operators::known_trap(op, &types[target], &types[target], || {
            conversions::convert(cast, &types[right.ty], &types[target], value)
        })
        .is_some()
    }

    /// An unsuffixed literal may take a different type after an edit.
    fn literal_fits(&self, written: Id<ast::Expr>, right: &Expr, target: TypeId) -> bool {
        let tree = &self.checker.module().ast;
        let written = tree.unparenthesized(written);
        let (number, negative) = match tree.exprs[written] {
            ast::Expr::Unary {
                op: UnaryOp::Negate,
                value,
            } => (value, true),
            _ => (written, false),
        };
        let Some(literal) = super::unsuffixed_literal(tree, number) else {
            return false;
        };
        let types = &self.checker.tables.types;
        let ty = types.identity(target);
        if !PartialType::number(literal).takes_type(ty) {
            return false;
        }
        match (ty, &types[right.ty], &right.kind) {
            (
                Type::Integer(to),
                Type::Integer(from),
                ExprKind::Constant(constant::Value::Integer(bits)),
            ) => {
                let magnitude = negative.then(|| bigint::negate(from.bits, bits));
                to.fits(magnitude.as_ref().unwrap_or(bits).as_slice(), negative)
            }
            // A float must be rounded from the original digits at its new precision.
            (Type::Float(float), _, _) => float_value(&literal, negative, *float).is_some(),
            _ => false,
        }
    }

    /// The error for `op`, marked at `span`, applied to `operand` of the
    /// type `ty`, which `fits` rejects.
    fn invalid_operand(
        &self,
        op: &str,
        ty: TypeId,
        operand: Id<ast::Expr>,
        span: Span,
        fits: impl Fn(&Types, TypeId) -> bool,
    ) -> Diagnostic {
        let message = self.invalid_operand_message(op, ty);
        let types = &self.checker.tables.types;
        self.type_error(
            diagnostics::INVALID_OPERATION,
            message,
            span,
            operand,
            ty,
            |ty| !types.is_open(ty) && fits(types, ty) && types.is_copy(ty),
        )
    }

    pub(crate) fn explain_uncompared(
        &self,
        diagnostic: Diagnostic,
        (path, part): (String, TypeId),
    ) -> Diagnostic {
        let part = self.checker.type_text(part);
        if path.is_empty() {
            return diagnostic.note(format!("`{part}` does not define `==`"));
        }
        let note = format!("its part `{path}` is of the type `{part}`, which does not define `==`");
        let help = "compare the parts that can be compared, one by one";
        diagnostic.note(note).help(help)
    }

    /// The message for the operator `op` used on a value of the type `ty`,
    /// which it does not apply to.
    pub(crate) fn invalid_operand_message(&self, op: &str, ty: TypeId) -> String {
        format!(
            "operator `{op}` cannot be applied to `{}`",
            self.checker.type_text(ty)
        )
    }

    /// `value as ty`, written at `span`: `value` as a value of the type
    /// `ty`, which its type converts to with `as` or without it
    /// (`Types::conversion`). A number literal takes the type `ty` if it
    /// can, so `300 as u8` is an error.
    pub(super) fn check_cast(
        &mut self,
        value: Id<ast::Expr>,
        ty: Id<ast::Type>,
        span: Span,
    ) -> Expr {
        let to = self.checker.resolve_value_type(ty);
        let checked = self.check_expr(value, Some(to));
        let value_span = self.checker.module().ast.exprs.span(value);
        if checked.ty == TypeId::INVALID || to == TypeId::INVALID {
            let operand = self.body.add(checked, value_span);
            return self.body.failed_expr(to, &[operand.into()]);
        }
        let found = checked.ty;
        let conversion = self.checker.tables.types.conversion(found, to);
        if let Some(converted) = self.convert(checked, value_span, to, conversion) {
            return converted;
        }
        let (found_text, to_text) = self.checker.type_texts(found, to);
        let message = format!("`{found_text}` cannot be converted to `{to_text}`");
        let types = &self.checker.tables.types;
        let diagnostic = self.type_error(
            diagnostics::INVALID_CAST,
            message,
            span,
            value,
            found,
            |ty| types.read_conversion(ty, to).is_some(),
        );
        self.checker.report(diagnostic);
        Expr::INVALID
    }
}

/// Round from the written digits directly to the target precision.
fn float_value(
    literal: &literal::numeric::Literal,
    negative: bool,
    float: Float,
) -> Option<constant::Value> {
    let value = match float {
        Float::F32 => literal.float_value::<f32>().map(f64::from),
        Float::F64 => literal.float_value::<f64>(),
    }?;
    Some(constant::Value::Float(
        if negative { -value } else { value }.to_bits(),
    ))
}

/// `rawptr + usize` advances by a byte count. Other non-shift operations
/// take a right operand of the left type.
fn right_target(types: &Types, op: BinaryOp, left: TypeId) -> TypeId {
    if op == BinaryOp::Add && matches!(types[left], Type::RawPointer { target: None }) {
        types.usize
    } else {
        left
    }
}

impl<'a> Target<'a> {
    pub(super) fn number_target(
        &self,
        builder: &builder::ThirBuilder<'_, '_, '_>,
        written: Id<ast::Expr>,
    ) -> Result<TypeContext<'a>, PartialType> {
        if let Self::Unplaced { width, .. } = self {
            return builder.leading_number(written).map_or(Ok(*width), Err);
        }
        Ok(self
            .literal_hint(&builder.checker.tables.types)
            .expect("known target"))
    }

    /// In `1 + x` the type of x can already rule out a parameter.
    /// A shift count cannot tell us the width of its left operand.
    pub(super) fn binary_target(
        &self,
        builder: &builder::ThirBuilder<'_, '_, '_>,
        written: Id<ast::Expr>,
        op: BinaryOp,
        left: Id<ast::Expr>,
        right: Id<ast::Expr>,
    ) -> Result<(PartialType, TypeContext<'a>), PartialType> {
        let input = PartialType::Binary(op);
        if let Self::Unplaced { width, .. } = self {
            if op.compares() {
                return Ok((PartialType::Typed(TypeId::BOOL), *width));
            }
            let tree = &builder.checker.module().ast;
            if !op.shifts()
                && let Some(literal) =
                    super::unsuffixed_literal(tree, super::value_source(tree, left))
                && builder.leading_number(right).is_none()
            {
                let number = PartialType::number(literal);
                // In a floating context, `1 + x` and `1.0 + x` both give
                // x that width. An integer peer can still widen `1 + x`.
                if let Some(ty) = width.fixed_number(builder.checker, number)
                    && matches!(builder.checker.tables.types[ty], Type::Float(_))
                {
                    return Err(number);
                }
                return Ok((if literal.is_float() { number } else { input }, *width));
            }
        }
        Ok((input, self.number_target(builder, written)?))
    }
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// Start with the leading literal. Checking a binary operation can narrow
    /// its requirements, but a shift count never constrains the result.
    pub(super) fn leading_number(&self, written: Id<ast::Expr>) -> Option<PartialType> {
        let tree = &self.checker.module().ast;
        let id = super::value_source(tree, written);
        let (input, child) = match tree.exprs[id] {
            ast::Expr::Unary { op, value } if op != UnaryOp::LogicalNot => {
                (PartialType::Unary(op), value)
            }
            ast::Expr::Binary { op, left, .. } if !op.compares() => (PartialType::Binary(op), left),
            _ => return super::unsuffixed_literal(tree, id).map(PartialType::number),
        };
        if let Some(number) = self.leading_numbers.borrow().get(&id.index()) {
            return *number;
        }
        let mut number = source::grow_stack(|| self.leading_number(child));
        // In `(1 + 2) << 3` the literal can take a float, but the shift cannot.
        if let Some(PartialType::Number { float, .. }) = &mut number {
            *float &= input.fits(self.checker, TypeId::F64);
        }
        self.leading_numbers.borrow_mut().insert(id.index(), number);
        number
    }
}

impl TypeContext<'_> {
    /// Even if no parameter accepts `~x`, x must still be a number.
    pub(super) fn requires_number(self, checker: &Checker<'_, '_>) -> bool {
        if let Self::Pending(pending) = self
            && let Some(PartialType::Unary(op)) = pending.outer
        {
            return match op {
                UnaryOp::LogicalNot => false,
                UnaryOp::Negate | UnaryOp::BitNot => true,
            };
        }
        self.only_numeric_targets(checker, |_| true)
    }

    /// In `take(bool, u8)`, only `u8` can receive a sum. An open type or a
    /// nonnumeric alternative like `rawptr + usize` leaves the width unsettled.
    fn only_numeric_targets(
        self,
        checker: &Checker<'_, '_>,
        mut test: impl FnMut(TypeId) -> bool,
    ) -> bool {
        let types = &checker.tables.types;
        let Self::Pending(pending) = self else {
            return self.all_numbers(types, test);
        };
        let mut found = false;
        for ty in pending.types() {
            let target = literals::literal_target(types, ty);
            if pending
                .outer
                .is_some_and(|input| !input.fits_target(checker, target))
            {
                continue;
            }
            if !types[target].is_number() || !test(target) {
                return false;
            }
            found = true;
        }
        found
    }

    /// A missing argument leaves placement open even when every slot agrees
    /// on the width of the literal inside a block or an operator.
    pub(super) fn fixed_number(
        self,
        checker: &Checker<'_, '_>,
        input: PartialType,
    ) -> Option<TypeId> {
        let Self::Pending(pending) = self else {
            return None;
        };
        let types = &checker.tables.types;
        if let Some(ty) = pending.common_width(types)
            && input.takes_type(&types[ty])
        {
            return Some(ty);
        }
        // In `1.0 + { 1 / 0 }`, integer slots cannot make the division integer.
        let fallback = match input {
            PartialType::Number { integer: false, .. } => TypeId::F64,
            PartialType::Typed(ty) if matches!(types[ty], Type::Float(_)) => ty,
            _ => return None,
        };
        let alternative = pending
            .types()
            .any(|ty| !types.same(ty, fallback) && input.fits(checker, ty));
        (!alternative).then_some(fallback)
    }

    fn all_numbers(self, types: &Types, mut test: impl FnMut(TypeId) -> bool) -> bool {
        self.literal_candidates()
            .is_some_and(|mut choices| choices.all(|ty| types[ty].is_number() && test(ty)))
    }
}

impl PartialType {
    /// `7` can take either type, `0x7` only integers and `7.0` only floats.
    pub(super) fn number(literal: literal::numeric::Literal<'_>) -> Self {
        Self::Number {
            integer: !literal.is_float(),
            float: literal.base == 10,
        }
    }

    pub(super) fn takes_type(self, ty: &Type) -> bool {
        matches!(
            (self, ty),
            (Self::Number { integer: true, .. }, Type::Integer(_))
                | (Self::Number { float: true, .. }, Type::Float(_))
        )
    }
}

pub(super) fn unary_takes(types: &Types, op: UnaryOp, ty: TypeId) -> bool {
    match op {
        UnaryOp::Negate => types[ty].is_number(),
        UnaryOp::LogicalNot => types[ty] == Type::Bool,
        UnaryOp::BitNot => matches!(types[ty], Type::Integer(_)),
    }
}

/// An operator rejects the whole operand or, for equality, its first
/// incomparable part. Keep the path so diagnostics need no second walk.
pub(crate) fn unsupported_part(
    types: &Types,
    op: BinaryOp,
    ty: TypeId,
) -> Option<(String, TypeId)> {
    let operand = &types[ty];
    if operand.is_decided_per_copy() {
        return None;
    }
    let accepts = match op {
        BinaryOp::Add => {
            operand.is_number() || matches!(operand, Type::RawPointer { target: None })
        }
        BinaryOp::Subtract
        | BinaryOp::Multiply
        | BinaryOp::Divide
        | BinaryOp::Remainder
        | BinaryOp::LessThan
        | BinaryOp::LessOrEqual
        | BinaryOp::GreaterThan
        | BinaryOp::GreaterOrEqual => operand.is_number(),
        BinaryOp::ShiftLeft
        | BinaryOp::ShiftRight
        | BinaryOp::BitAnd
        | BinaryOp::BitOr
        | BinaryOp::BitXor => matches!(operand, Type::Integer(_)),
        BinaryOp::EqualTo | BinaryOp::NotEqualTo => return uncompared_part(types, ty),
        BinaryOp::LogicalAnd | BinaryOp::LogicalOr => *operand == Type::Bool,
    };
    (!accepts).then(|| (String::new(), ty))
}

/// The first part of a value of the type `ty` that `==` cannot compare,
/// with the path that reaches it (`.0`, `[_]`, `?`, `.*`, joined), or the type
/// itself with an empty path: `None` when `==` compares the type. A tuple,
/// an array, a slice, an optional or a reference compares when every part
/// does; `&str` and `&cstr` compare by content; a number, `bool` or raw
/// pointer compares; another type does not define `==`. A type each
/// copy decides, each copy decides.
fn uncompared_part(types: &Types, ty: TypeId) -> Option<(String, TypeId)> {
    // A step becomes text only on the way back from a part that does not
    // compare, so a type that compares, the common case, builds none.
    let within = |step: &dyn fmt::Display, part: TypeId| {
        uncompared_part(types, part).map(|(path, found)| (format!("{step}{path}"), found))
    };
    match &types[ty] {
        Type::Tuple { parts } => (parts.iter().enumerate())
            .find_map(|(place, &part)| within(&format_args!(".{place}"), part)),
        &Type::Array { element, .. } | &Type::Slice { element, .. } => within(&"[_]", element),
        &Type::Optional { value } => within(&"?", value),
        &Type::Reference { target, .. } => within(&".*", target),
        Type::Str | Type::CString => None,
        found if found.is_decided_per_copy() || found.compares_held() => None,
        _ => Some((String::new(), types.real(ty))),
    }
}

#[cfg(test)]
mod tests {
    //! Number suffixes, and `==` on values made of parts.

    use crate::testing;

    #[test]
    fn unsettled_width_keeps_the_operand_error() {
        for (a, b, argument, blamed) in [
            ("bool", "u8", "-(if ok { true } else { 1 })", "true"),
            ("f32", "f64", "~(if ok { 1 } else { true })", "true"),
            ("bool", "u8", "(if ok { true } else { 1 }) && true", "1"),
            ("u8", "bool", "(if ok { 1 } else { false }) || true", "1"),
            ("f64", "i32", "(if ok { 1 } else { true }) / 0", "true"),
            (
                "u8",
                "bool",
                "(match ok { true => 1, false => true }) + 0",
                "true",
            ),
            ("bool", "u8", "(if ok { 1 } else { true }) + { 0 }", "true"),
            ("bool", "u8", "(if ok { 1 } else { 2 }) + 1.5", "1.5"),
            (
                "u8",
                "bool",
                "(match ok { true => 1, false => 2 }) + 1.5",
                "1.5",
            ),
            ("u8", "u16", "1 + 2 + true + 4", "true"),
            ("u16", "u8", "1 + 2 + true + 4", "true"),
            ("u8", "f64", "1 + 2 + true + 4", "true"),
            ("u8", "u16", "1 + 2 + none", "none"),
            ("u8", "u16", "(1 + 2) + if ok { 1 } else { true }", "true"),
            ("u8", "u8", "{x} + 1 + 2", "{x} + 1 + 2"),
            ("u8", "f32", "(1 + u) + x", "x"),
            ("u8", "f32", "(1 + 1u8) + x", "+"),
            ("u8", "f32", "(1 + u) + (1 + 1.0)", "+"),
            ("f32", "u8", "(1 + (1 + 1u8)) + x", "+"),
            ("u8", "f32", "(1 + (0xab + 1)) + x", "+"),
            ("f32", "u8", "(1 + 1.0) + u", "+"),
            ("f32", "f64", "1 + 2 + (0xab + 1)", "(0xab + 1)"),
            ("f32", "f64", "1 + 2 + {0xab + 1}", "{0xab + 1}"),
        ] {
            let (_, errors) = testing::bodies(&format!(
                "fn take(a: {a}, b: {b}) {{}} fn f(ok: bool, x: f32, u: u8) {{ take({argument}); }}"
            ));
            assert_eq!(errors.len(), 2, "{argument}: {errors:?}");
            assert!(
                errors
                    .iter()
                    .any(|(code, _, at)| *code == "T0001" && at == blamed),
                "{argument}: {errors:?}"
            );
            assert!(errors.iter().any(|(code, _, _)| *code == "T0006"));
        }
    }

    /// A number's suffix names its type, whatever base the number is
    /// written in; one `_` may come before it.
    #[test]
    fn number_suffixes() {
        let unsupported = |suffix: &str| format!("unsupported numeric literal suffix `{suffix}`");
        for (literal, message) in [
            ("1i", unsupported("i")),
            ("1i_32", unsupported("i_32")),
            ("1i8_", unsupported("i8_")),
            ("1u", unsupported("u")),
            ("1f", unsupported("f")),
            ("0b1i", unsupported("i")),
            ("0o7u", unsupported("u")),
            ("5u8x", unsupported("u8x")),
            (
                "2.4i32",
                "integer suffix i32 cannot be used on a float literal".to_string(),
            ),
            (
                "1e3u8",
                "integer suffix u8 cannot be used on a float literal".to_string(),
            ),
        ] {
            let (_, reported) = testing::bodies(&format!("fn f() {{ let x = {literal}; }}"));
            let expected = testing::reported(&[("S0007", &message, literal)]);
            assert_eq!(reported, expected, "{literal}");
        }
        for literal in [
            "0", "0.5", "007", "01i32", "01f32", "1.5f32", "0x1f_u8", "0xffu24", "1_000i64",
            "1e3f64", "1usize", "1_usize", "0x1usize", "1_isize",
        ] {
            let (_, reported) = testing::bodies(&format!("fn f() {{ let x = {literal}; }}"));
            assert_eq!(reported, [], "{literal}");
        }
    }

    /// A tuple, an array and an optional compare when every part does, at
    /// any depth, beside `none` too.
    #[test]
    fn parts_that_compare() {
        let text = "fn f(a: (i32, [2]?bool), b: ?(u8, *i32)) -> bool {\n\
                    let empty: ?(u8, *i32) = none;\n\
                    return a == a && a != a && b == none && b == empty && none != b;\n\
                    }\n\
                    fn g(r: &i32, m: &mut (i32, bool)) -> bool {\n\
                    return r == r && m != m && (r, 1) == (r, 1);\n\
                    }";
        let (_, reported) = testing::bodies(text);
        assert_eq!(reported, []);
    }

    /// A slice, `&str` and `&cstr` compare by content.
    #[test]
    fn slices_and_text_compare() {
        let text = "fn f(a: &[]i32, b: &mut [](u8, bool), s: &str, c: &cstr) -> bool {\n\
                    return a == a && b != b && s == \"x\" && c == c\"y\" && c != c;\n\
                    }";
        let (_, reported) = testing::bodies(text);
        assert_eq!(reported, []);
    }

    /// Comparing with `none` asks only whether a value is held, so the inner
    /// type needs no `==`.
    #[test]
    fn none_beside_a_part_that_does_not_compare() {
        let text = "struct P { x: i32 }\n\
                    fn f(maybe: ?P) -> bool {\n\
                    return maybe == none && none == maybe && maybe != none;\n\
                    }";
        let (_, reported) = testing::bodies(text);
        assert_eq!(reported, []);
    }

    /// One part that does not define `==`, at any depth, refuses the whole
    /// type, left of a `none` or of a right operand with its own error too.
    #[test]
    fn a_part_that_does_not_compare() {
        let text = "struct P { x: i32 }\n\
                    fn f(p: P, maybe: ?P, rows: [1](i32, P)) {\n\
                    let e = &p == &p;\n\
                    let a = maybe == maybe;\n\
                    let b = rows != rows;\n\
                    let c = (p, 1) == (p, true);\n\
                    let d = (1, 2) < (1, 2);\n\
                    }";
        let (_, reported) = testing::bodies(text);
        let expected = testing::reported(&[
            ("T0004", "operator `==` cannot be applied to `&P`", "=="),
            ("T0004", "operator `==` cannot be applied to `?P`", "=="),
            (
                "T0004",
                "operator `!=` cannot be applied to `[1](i32, P)`",
                "!=",
            ),
            (
                "T0001",
                "mismatched types: expected `i32`, found `bool`",
                "true",
            ),
            (
                "T0004",
                "operator `==` cannot be applied to `(P, i32)`",
                "==",
            ),
            (
                "T0004",
                "operator `<` cannot be applied to `(i32, i32)`",
                "<",
            ),
        ]);
        assert_eq!(reported, expected);
    }
}
