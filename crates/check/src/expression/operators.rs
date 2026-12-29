//! Checking operators: number literals, `as`, unary and binary operators,
//! folded when their operands are constants.

use std::fmt;

use arena::Id;
use bigint::Limbs;
use diagnostics::Diagnostic;
use mir::constant;
use model::editor_facts::FactKind;
use model::semantic_types::Conversion;
use model::semantic_types::Float;
use model::semantic_types::Type;
use model::semantic_types::TypeId;
use model::semantic_types::Types;
use model::thir::Expr;
use model::thir::ExprKind;
use source::Span;
use tree::ast;
use tree::operators::BinaryOp;
use tree::operators::UnaryOp;

use crate::builder;
use crate::expression::expected::CandidateTypes;
use crate::expression::expected::Expected;
use crate::expression::expected::PartialType;
use crate::expression::unsuffixed_literal;
use crate::fold::conversions::exact_integer;
use crate::fold::operators::known_trap;

impl builder::ThirBuilder<'_, '_, '_> {
    /// The number literal at `number`, or its negation written at `negated`
    /// (`-128`, which fits `i8` where `128` does not). It takes its suffix's
    /// type, else the type `expected` if it can (`takes_type`), else `i32` or
    /// `f64`. Its type is recorded even when its value does not fit.
    pub(super) fn check_number(
        &mut self,
        number: Span,
        negated: Option<Span>,
        expected: Expected<'_>,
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
            return self.failed_expr(ty, &[]);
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

    /// `op operand`, written at `span`.
    pub(super) fn check_unary(
        &mut self,
        op: UnaryOp,
        operand: Id<ast::Expr>,
        span: Span,
        expected: Expected<'_>,
    ) -> Expr {
        let tree = &self.checker.module().ast;
        let operand_span = tree.exprs.span(operand);
        // Only a literal right after `-` is a negative literal: `-(128)`
        // negates `128`, which does not fit `i8`.
        if op == UnaryOp::Negate && matches!(tree.exprs[operand], ast::Expr::Number) {
            return self.check_number(operand_span, Some(span), expected);
        }
        let expected = match op {
            UnaryOp::LogicalNot => Expected::Exact(TypeId::BOOL),
            _ => expected,
        };
        let checked = self.check_numeric_operand(operand, expected);
        if checked.is_invalid() {
            let ty = checked.ty;
            let operand = self.body.add(checked, operand_span);
            return self.failed_expr(ty, &[operand.into()]);
        }
        let types = &self.checker.tables.types;
        let ty = &types[checked.ty];
        let fits = |types: &Types, ty: TypeId| unary_takes(types, op, ty);
        if expected.all_numbers(types, |ty| !fits(types, ty)) {
            self.invalid_candidate_operator(op.symbol(), span);
            return Expr::INVALID;
        }
        // On a type each copy decides, each copy decides whether it applies.
        if !ty.is_decided_per_copy() && !fits(types, checked.ty) {
            let diagnostic = self.invalid_operand(op.symbol(), checked.ty, operand, span, fits);
            self.checker.report(diagnostic);
            return Expr::INVALID;
        }
        let result = if op == UnaryOp::LogicalNot && ty.is_decided_per_copy() {
            TypeId::BOOL
        } else if matches!(expected, Expected::Candidates(_) | Expected::Pending(_))
            && ty.can_be_integer()
            && self.provisional_width(operand, &checked, expected)
        {
            TypeId::UNDECIDED
        } else {
            checked.ty
        };
        let kind = match checked.kind {
            ExprKind::Constant(constant) if result != TypeId::UNDECIDED => {
                ExprKind::Constant(crate::fold::operators::unary(op, ty, &constant))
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
    /// left one's.
    pub(super) fn check_binary(
        &mut self,
        op: BinaryOp,
        op_span: Span,
        left_operand: Id<ast::Expr>,
        right_operand: Id<ast::Expr>,
        expected: Expected<'_>,
        placing: bool,
    ) -> Expr {
        let tree = &self.checker.module().ast;
        let (left_span, right_span) = (
            tree.exprs.span(left_operand),
            tree.exprs.span(right_operand),
        );
        let comparison = op.compares();
        // `none` takes its type from the other operand, so `none == p` is
        // checked as `p == none`: the same result, and `none` does nothing.
        if matches!(op, BinaryOp::EqualTo | BinaryOp::NotEqualTo)
            && matches!(tree.exprs[left_operand], ast::Expr::None)
            && !matches!(tree.exprs[right_operand], ast::Expr::None)
        {
            return self.check_binary(op, op_span, right_operand, left_operand, expected, placing);
        }
        let expected = if comparison {
            Expected::Infer
        } else {
            expected
        };
        let left = self.check_numeric_operand(left_operand, expected);
        let open = self.provisional_width(left_operand, &left, expected);
        // A deferred block can fix its peer's type without being ready for evaluation.
        let right_hint = open.then_some(expected).filter(|hint| {
            !left.is_invalid()
                || hint
                    .fixed_float(self.checker, PartialType::Typed(left.ty))
                    .is_none()
        });
        // Comparing with `none` reads only whether a value is held, so the
        // inner type needs no `==`.
        let equality = matches!(op, BinaryOp::EqualTo | BinaryOp::NotEqualTo);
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
            && matches!(
                (op, &left.kind),
                (
                    BinaryOp::LogicalAnd,
                    ExprKind::Constant(constant::Value::Bool(false))
                ) | (
                    BinaryOp::LogicalOr,
                    ExprKind::Constant(constant::Value::Bool(true))
                )
            );
        let outer = skips_right
            .then(|| std::mem::replace(&mut self.evaluation, builder::Evaluation::Runtime));
        let right = self.check_binary_right(
            op,
            left.ty,
            left_operand,
            right_operand,
            op_span,
            None,
            right_hint,
        );
        if let Some(outer) = outer {
            self.evaluation = outer;
        }
        // Even a failed operation can have operands with independent effects.
        let (mut right, mut ty) = match right {
            Err(right) => (right, TypeId::INVALID),
            Ok(right) if comparison => (right, TypeId::BOOL),
            Ok(right) if op.short_circuits() => {
                let ty = self.choice_type([left.ty, right.ty], Some(left.ty));
                (right, ty)
            }
            Ok(right) if open && !op.shifts() && right.ty != TypeId::UNDECIDED => {
                let ty = right.ty;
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
            && let Expected::Pending(pending) = expected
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
            (typed || op.can_trap()).then_some(&pending.checks)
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
                self.checker.tables.types[value.ty].can_be_integer() && !value.is_invalid()
            };
            if placing
                || !matches!(expected, Expected::Candidates(_) | Expected::Pending(_))
                || ty == TypeId::INVALID
                || !usable(left_id)
                || !usable(right_id)
            {
                return self.failed_expr(ty, &[left_id.into(), right_id.into()]);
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
    pub(crate) fn common_integer(&self, expr: &Expr, hint: Expected<'_>) -> Option<Expr> {
        let Expected::Candidates(choices) = hint else {
            return None;
        };
        if expr.ty != TypeId::UNDECIDED {
            return None;
        }
        let types = &self.checker.tables.types;
        let mut common = None;
        for ty in hint.literal_candidates(types)? {
            let value = self.integer_at(expr, ty, choices)?;
            let value = exact_integer(&value, &types[ty], &types[TypeId::I32])?;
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

    /// Intermediate values can differ even when the answer agrees, as in
    /// `(2 << 7) & 1` at u8 and u64. Only fold checked operations with an unsettled width.
    fn integer_at(
        &self,
        expr: &Expr,
        ty: TypeId,
        choices: &CandidateTypes,
    ) -> Option<constant::Value> {
        let types = &self.checker.tables.types;
        let target = &types[ty];
        if let ExprKind::Constant(value) = &expr.kind {
            return exact_integer(value, &types[expr.ty], target);
        }
        if expr.ty != TypeId::UNDECIDED {
            return None;
        }
        let exprs = &self.body.exprs;
        source::grow_stack(|| match expr.kind {
            ExprKind::Convert(value)
                if PartialType::Typed(exprs[value].ty).fits(self.checker, ty) =>
            {
                self.integer_at(&exprs[value], ty, choices)
            }
            ExprKind::Unary { op, value } => {
                let operand = self.integer_at(&exprs[value], ty, choices)?;
                Some(crate::fold::operators::unary(op, target, &operand))
            }
            ExprKind::Binary { op, left, right } => {
                let left = self.integer_at(&exprs[left], ty, choices)?;
                let right_type = if op.shifts() { exprs[right].ty } else { ty };
                let operand = || self.integer_at(&exprs[right], right_type, choices);
                let right = if op.can_trap() && !op.shifts() && exprs[right].ty == TypeId::UNDECIDED
                {
                    choices.divisor(right, ty, operand)?
                } else {
                    operand()?
                };
                crate::fold::operators::binary(op, target, &left, &types[right_type], &right).ok()
            }
            _ => None,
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
        let value = crate::fold::operators::binary(op, &types[left.ty], a, &types[right.ty], b)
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
        open: Option<Expected<'_>>,
    ) -> Result<Expr, Expr> {
        let left_span = self.checker.module().ast.exprs.span(left_operand);
        let shift = op.shifts();
        let fits = |types: &Types, ty: TypeId| operator_takes(types, op, ty);
        let types = &self.checker.tables.types;
        // An unresolved left operand cannot choose a width. All choices can
        // still require an integer on the right, including a nonzero divisor.
        if left == TypeId::INVALID && open.is_some_and(|hint| shift || hint.all_integers(types)) {
            left = TypeId::UNDECIDED;
        }
        let mut left_fits = fits(types, left);
        let rejected = open.is_some_and(|hint| hint.all_numbers(types, |ty| !fits(types, ty)));
        // `==` compares two values of one type, so its right operand is
        // matched to the left one even when that type does not define `==`,
        // but has values. Matching another operator's to a left one it
        // rejects would blame the right one.
        let equality = matches!(op, BinaryOp::EqualTo | BinaryOp::NotEqualTo);
        let right_is_none = matches!(
            self.checker.module().ast.exprs[right_operand],
            ast::Expr::None
        );
        let mut right = if equality && !left_fits && right_is_none {
            // `none` holds nothing to check: the left operand's error is the
            // one mistake.
            Expr::INVALID
        } else if shift || rejected || !left_fits && (!equality || left.gives_no_value()) {
            // Beside a left operand of no known type, the right one's is
            // not known either: a `none` there needs none.
            let hint = if left == TypeId::INVALID {
                open.unwrap_or(Expected::Exact(TypeId::INVALID))
            } else {
                Expected::Infer
            };
            self.check_expr(right_operand, hint)
        } else if op.short_circuits() {
            // It runs only when the left one does not decide: a way of a
            // choice, as an `if`'s.
            self.check_way(right_operand, &mut Expected::Exact(left))
        } else {
            let (checked, right_type) = if let Some(hint) = open {
                let checked = if matches!(hint, Expected::Pending(_))
                    && types[left].can_be_integer()
                    && leading_number(&self.checker.module().ast, right_operand).is_some()
                {
                    self.check_expr(right_operand, hint)
                } else {
                    self.check_numeric_operand(right_operand, hint)
                };
                if self.rejects_integer(right_operand, &checked, hint) {
                    let span = self.checker.module().ast.exprs.span(right_operand);
                    self.rejected_operand(op, checked.ty, span);
                    return Err(checked);
                }
                let (checked, shared) = self.check_peer(left_operand, left, right_operand, checked);
                left = shared;
                left_fits = fits(&self.checker.tables.types, left);
                (checked, shared)
            } else {
                let target = right_target(&self.checker.tables.types, op, left);
                (self.check_expr(right_operand, Some(target)), target)
            };
            let found = checked.ty;
            match self.coerce(checked, right_operand, right_type) {
                Ok(right) => right,
                Err((mut mismatch, conversion)) => {
                    let checker = &self.checker;
                    let tree = &checker.module().ast;
                    if unsuffixed_literal(tree, left_operand).is_some_and(|literal| {
                        PartialType::number(literal)
                            .takes_type(checker.tables.types.identity(found))
                    }) {
                        // The suffix names the type itself, not an alias.
                        let literal = tree.file.slice(left_span);
                        let found = checker.type_text(checker.tables.types.real(found));
                        let help =
                            format!("write `{literal}{found}` to give the left literal that type");
                        mismatch = mismatch.help(help, Vec::new());
                    } else {
                        mismatch = self.help_cast(mismatch, right_operand, conversion, right_type);
                    }
                    self.checker.report(mismatch);
                    Expr::INVALID
                }
            }
        };
        if left == TypeId::INVALID {
            return Err(right);
        }
        if rejected {
            self.invalid_candidate_operator(op.symbol(), op_span);
            return Err(right);
        }
        // An error in the right operand does not make the left one fit.
        if !left_fits {
            let declaration = self.checker.current_declaration();
            let accepts = |types: &Types, ty| {
                write_path.is_none_or(|writable| writable && self.writes_through(left))
                    && fits(types, ty)
                    && self.right_fits(op, ty, right_operand, &right, shift)
            };
            let mut diagnostic = self
                .invalid_operand(op.symbol(), left, left_operand, op_span, accepts)
                .label(declaration, left_span, "");
            if equality {
                diagnostic = self.explain_uncompared(diagnostic, left);
            }
            self.checker.report(diagnostic);
            return Err(right);
        }
        if right.ty == TypeId::INVALID {
            return Err(right);
        }
        let right_span = self.checker.module().ast.exprs.span(right_operand);
        let types = &self.checker.tables.types;
        if shift && !fits(types, right.ty) {
            let count = self.checker.type_text(right.ty);
            let message = format!("a shift count must be an integer, found `{count}`");
            let diagnostic = self.type_error(
                diagnostics::INVALID_OPERATION,
                message,
                right_span,
                right_operand,
                right.ty,
                |ty| !types.is_open(ty) && fits(types, ty),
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
        if let Some(message) = self.trap_message(op, &right, open.unwrap_or(Expected::Exact(left)))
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
        hint: Expected<'_>,
        argument_rejected: bool,
    ) {
        if checks.is_empty() {
            return;
        }
        let mut single = CandidateTypes::default();
        let widths = match hint {
            Expected::Exact(ty) => {
                single.types.push(ty);
                Expected::Candidates(&single)
            }
            Expected::Candidates(_) => hint,
            _ => return,
        };
        for (op, right) in checks {
            let operand = &self.body.exprs[right];
            // Placement already checks a rejected argument's type. Other
            // operands can still fail independently, even in another branch.
            if !argument_rejected
                && let ExprKind::Convert(id) = operand.kind
                && operand.ty == TypeId::UNDECIDED
                && self.rejects_width(self.body.exprs[id].ty, widths)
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
        let found = self.checker.type_text(ty);
        let op = op.symbol();
        let message = format!("no matching type accepts `{found}` as the right operand of `{op}`");
        self.checker
            .error(diagnostics::TYPE_MISMATCH, message, span);
    }

    fn trap_message(&self, op: BinaryOp, right: &Expr, hint: Expected<'_>) -> Option<String> {
        let ExprKind::Constant(value) = &right.kind else {
            return None;
        };
        let types = &self.checker.tables.types;
        let trap = |ty| known_trap(op, &types[ty], &types[right.ty], || value);
        match hint {
            Expected::Exact(ty) => trap(ty),
            _ if op.shifts() => hint
                .all_numbers(types, |ty| trap(ty).is_some())
                .then(|| "shift count is out of range for all matching types".to_owned()),
            _ if hint.all_integers(types) => trap(right.ty),
            _ => None,
        }
    }

    /// A typed integer can rule out every width. A literal's default i32 cannot.
    pub(crate) fn rejects_integer(
        &self,
        written: Id<ast::Expr>,
        checked: &Expr,
        hint: Expected<'_>,
    ) -> bool {
        self.rejects_width(checked.ty, hint) && !self.provisional_width(written, checked, hint)
    }

    fn rejects_width(&self, ty: TypeId, hint: Expected<'_>) -> bool {
        let types = &self.checker.tables.types;
        matches!(types[ty], Type::Integer(_))
            && hint.all_numbers(types, |target| {
                matches!(types[target], Type::Integer(_))
                    && !PartialType::Typed(ty).fits(self.checker, target)
            })
    }

    fn invalid_candidate_operator(&mut self, op: &str, span: Span) {
        let message = format!("operator `{op}` cannot be applied to any matching parameter type");
        self.checker
            .error(diagnostics::INVALID_OPERATION, message, span);
    }

    /// Would the already checked right operand work after adding `.*` on
    /// the left? A literal may now have a different expected type.
    fn right_fits(
        &self,
        op: BinaryOp,
        left: TypeId,
        written: Id<ast::Expr>,
        right: &Expr,
        shift: bool,
    ) -> bool {
        let types = &self.checker.tables.types;
        if right.is_invalid() || types.is_open(right.ty) {
            return false;
        }
        let value = match &right.kind {
            ExprKind::Constant(value) => Some(value),
            _ => None,
        };
        let safe = |ty: TypeId| {
            value.is_none_or(|v| known_trap(op, &types[left], &types[ty], || v).is_none())
        };
        if shift {
            return operator_takes(types, op, right.ty) && safe(right.ty);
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
        value.is_none_or(|v| {
            known_trap(op, &types[left], &types[target], || {
                crate::fold::conversions::convert(cast, &types[right.ty], &types[target], v)
            })
            .is_none()
        })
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
        let Some(literal) = unsuffixed_literal(tree, number) else {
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

    /// `diagnostic`, which says `==` cannot compare a value of the type
    /// `ty`, with why: the part that does not define `==`, and the path that
    /// reaches it in the value. The note stays true once a type can define
    /// `==`; only the help would change.
    pub(crate) fn explain_uncompared(&self, diagnostic: Diagnostic, ty: TypeId) -> Diagnostic {
        let Some((path, part)) = uncompared_part(&self.checker.tables.types, ty) else {
            return diagnostic;
        };
        let part = self.checker.type_text(part);
        if path.is_empty() {
            return diagnostic.note(format!("`{part}` does not define `==`"));
        }
        let note = format!("its part `{path}` is of the type `{part}`, which does not define `==`");
        let help = "compare the parts that can be compared, one by one";
        diagnostic.note(note).help(help, Vec::new())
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
            return self.failed_expr(to, &[operand.into()]);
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

/// Follow only the operand that supplies an arithmetic expression's type.
/// A comparison gives bool and a shift count has its own type.
pub(super) fn leading_number(tree: &ast::Tree, mut id: Id<ast::Expr>) -> Option<PartialType> {
    loop {
        id = tree.unwrapped(id);
        id = match tree.exprs[id] {
            ast::Expr::Unary { op, value } if op != UnaryOp::LogicalNot => value,
            ast::Expr::Binary { op, left, .. } if !op.compares() => left,
            _ => return unsuffixed_literal(tree, id).map(PartialType::number),
        };
    }
}

impl Expected<'_> {
    fn all_integers(self, types: &Types) -> bool {
        self.literal_candidates(types)
            .is_some_and(|mut choices| choices.all(|ty| matches!(types[ty], Type::Integer(_))))
    }

    fn all_numbers(self, types: &Types, mut test: impl FnMut(TypeId) -> bool) -> bool {
        self.literal_candidates(types)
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

/// Whether `op` accepts `ty` on the left. Shifts apply this rule to both
/// sides independently. Each can be an integer of a different width.
pub(crate) fn operator_takes(types: &Types, op: BinaryOp, ty: TypeId) -> bool {
    let operand = &types[ty];
    if operand.is_decided_per_copy() {
        return true;
    }
    match op {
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
        BinaryOp::EqualTo | BinaryOp::NotEqualTo => uncompared_part(types, ty).is_none(),
        BinaryOp::LogicalAnd | BinaryOp::LogicalOr => *operand == Type::Bool,
    }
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
