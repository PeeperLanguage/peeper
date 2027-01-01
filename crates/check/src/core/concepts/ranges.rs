//! Ranges: the checker's file for `a..b`, `a..=b`, `a..b:step`, and `..b` or
//! `a..` before a `]`, as the parser reads them. A range value is checked into
//! the built-in type `range[T]`, so the phases after it know nothing of this
//! file.

use crate::Checker;
use crate::core::builder;
use crate::core::expression::expected::TypeContext;
use crate::core::expression::operators::CandidateTypes;
use crate::core::expression::unsuffixed_literal;
use arena::Id;
use bigint::Limbs;
use mir::constant;
use model::semantic_types;
use model::thir;
use source::Span;
use tree::ast;

impl Checker<'_, '_> {
    /// `range[element]`, written or made at `span`: invalid when `element`
    /// is, reported when it is not an integer.
    pub(in crate::core) fn range_type(
        &mut self,
        element: semantic_types::TypeId,
        span: Span,
    ) -> semantic_types::TypeId {
        if element == semantic_types::TypeId::INVALID {
            return element;
        }
        if let Some(range) = self.tables.types.range(element) {
            return range;
        }
        let found = self.type_text(element);
        let message = format!("a range's values must be integers, found `{found}`");
        self.error(diagnostics::INVALID_TYPE, message, span)
    }
}

/// The step of a range, written `step` or else 1 at `range_span`, of
/// the range type's step type `step_type` (`Types::range`), and not a
/// constant zero. With an invalid `step_type`, after an error in the
/// ends, it is checked only for its own errors.
fn check_range_step(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    step: Option<Id<ast::Expr>>,
    step_type: TypeContext<'_>,
    range_span: Span,
) -> Id<thir::Expr> {
    let Some(step) = step else {
        let step_type = step_type
            .target()
            .unwrap_or(semantic_types::TypeId::INVALID);
        let one = match builder.checker.tables.types[step_type] {
            semantic_types::Type::Integer(unsigned) => thir::Expr {
                ty: step_type,
                kind: thir::ExprKind::Constant(constant::Value::Integer(Limbs::new(
                    unsigned.bits,
                    &[1],
                ))),
            },
            _ => thir::Expr::INVALID,
        };
        return builder.body.add(one, range_span);
    };
    let step = match step_type {
        TypeContext::Exact(semantic_types::TypeId::INVALID) => builder.add_expr(step, None),
        TypeContext::Exact(ty) if ty != semantic_types::TypeId::UNDECIDED => {
            builder.add_required(step, ty)
        }
        _ => {
            let value = builder.check_expr(step, step_type);
            let value = builder.common_integer(&value, step_type).unwrap_or(value);
            let span = builder.checker.module().ast.exprs.span(step);
            let checked = builder.body.add(value, span);
            if builder.require_integer(checked, "a range's step").is_some()
                && builder
                    .accepted_number(step, &builder.body.exprs[checked], step_type)
                    .is_none()
            {
                let name = builder.checker.type_text(builder.body.exprs[checked].ty);
                let message = format!("no matching range accepts a step of type `{name}`");
                builder
                    .checker
                    .error(diagnostics::TYPE_MISMATCH, message, span);
                return checked;
            }
            checked
        }
    };
    if let thir::ExprKind::Constant(constant::Value::Integer(limbs)) =
        &builder.body.exprs[step].kind
        && limbs.as_slice().iter().all(|&limb| limb == 0)
    {
        let span = builder.body.exprs.span(step);
        let message = "a range's step must not be zero";
        builder
            .checker
            .error(diagnostics::INVALID_OPERATION, message, span);
    }
    step
}
/// The range `start..end`, or `..=`, stepping by `start..end:step`, at
/// `span`: a `range[T]` of its ends' integer type `T`. A literal end
/// without a suffix takes the other end's type, or `T` when a
/// `range[T]` is `expected`; the step is of the range type's step type
/// and not a constant zero (`check_range_step`). A range without both
/// ends is not supported.
pub(crate) fn check_range(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    written: ast::WrittenRange,
    span: Span,
    expected: TypeContext<'_>,
) -> thir::Expr {
    let ast::WrittenRange {
        inclusive,
        start: Some(start),
        end: Some(end),
        step,
    } = written
    else {
        builder
            .checker
            .not_supported(span, "ranges without both ends");
        return thir::Expr::INVALID;
    };
    let types = &builder.checker.tables.types;
    let element_of = |ty| match types[ty] {
        semantic_types::Type::Range { element, .. } => Some(element),
        _ => None,
    };
    // The ends and the step take their widths from the same range. A default
    // i32 end in an incomplete expression cannot establish a u32 step.
    let mut widths = CandidateTypes::default();
    let elements = expected
        .literal_candidates()
        .and_then(|choices| choices.map(element_of).collect::<Option<Vec<_>>>());
    let hint = match elements {
        Some(elements) => {
            widths.types = elements;
            widths.for_literals(types)
        }
        None if matches!(expected, TypeContext::Unknown) => TypeContext::Unknown,
        None => expected
            .target()
            .and_then(element_of)
            .or_else(|| builder.unknown_part(expected.target()))
            .into(),
    };
    let (start, end, element) = builder.check_range_ends(start, end, hint);
    let ty = builder.checker.range_type(element, span);
    let types = &builder.checker.tables.types;
    // A branch can leave the end type unresolved. The enclosing range
    // still constrains the step, even if an end has an error of its own.
    let step_type = match types[ty] {
        semantic_types::Type::Range { element } if !types[element].is_decided_per_copy() => {
            TypeContext::Exact(types.range_step(element))
        }
        _ if step.is_some() && !widths.types.is_empty() => {
            for element in &mut widths.types {
                *element = types.range_step(*element);
            }
            match widths.types.as_slice() {
                [first, rest @ ..] if rest.iter().all(|ty| ty == first) => {
                    TypeContext::Exact(*first)
                }
                _ => widths.for_literals(types),
            }
        }
        semantic_types::Type::Range { .. } => TypeContext::Exact(semantic_types::TypeId::UNDECIDED),
        _ if matches!(expected, TypeContext::Unknown) => TypeContext::Unknown,
        _ => TypeContext::Exact(semantic_types::TypeId::INVALID),
    };
    let step = check_range_step(builder, step, step_type, span);
    if ty == semantic_types::TypeId::INVALID {
        return builder
            .body
            .failed_expr(ty, &[start.into(), end.into(), step.into()]);
    }

    thir::Expr {
        ty,
        kind: thir::ExprKind::Range {
            start,
            end,
            step,
            inclusive,
        },
    }
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// A written range and a pair of slice bounds infer their types the same way.
    pub(crate) fn check_range_ends<'t>(
        &mut self,
        start: Id<ast::Expr>,
        end: Id<ast::Expr>,
        hint: impl Into<TypeContext<'t>>,
    ) -> (Id<thir::Expr>, Id<thir::Expr>, semantic_types::TypeId) {
        let tree = &self.checker.module().ast;
        let (written, second) = if unsuffixed_literal(tree, start).is_some() {
            (end, start)
        } else {
            (start, end)
        };
        let hint = hint.into();
        let first = self.check_numeric_operand(written, hint);
        let first = self.body.add(first, tree.exprs.span(written));
        let mut ty = self.body.exprs[first].ty;
        // Only a type a range holds is given to the other end: matching it
        // to one the range rejects would blame that end too.
        let open = self.checker.tables.types[ty].is_decided_per_copy();
        let second = if open || !self.checker.tables.types[ty].can_be_integer() {
            // Keep errors independent of a missing or generic first bound.
            let target = if open { TypeContext::Exact(ty) } else { hint };
            let other = self.check_numeric_operand(second, target);
            let other = self.body.add(other, tree.exprs.span(second));
            let found = self.body.exprs[other].ty;
            if (open || ty == semantic_types::TypeId::INVALID)
                && found != semantic_types::TypeId::INVALID
                && !self.checker.tables.types[found].can_be_integer()
            {
                ty = found;
            }
            other
        } else if self.provisional_width(written, &self.body.exprs[first], hint) {
            let checked = self.check_numeric_operand(second, hint);
            let (checked, shared) = self.check_peer(written, ty, second, checked);
            ty = if self.checker.tables.types[shared].can_be_integer() {
                semantic_types::TypeId::UNDECIDED
            } else {
                shared
            };
            let value = self.require(checked, second, shared);
            self.body.add(value, tree.exprs.span(second))
        } else {
            self.add_required(second, ty)
        };
        if written == end {
            (second, first, ty)
        } else {
            (first, second, ty)
        }
    }

    /// Read a written range directly when its operands are already numbers.
    /// Invalid ends or a zero step have their own errors.
    pub(crate) fn literal_range_count(
        &self,
        range: Id<thir::Expr>,
        element: semantic_types::TypeId,
    ) -> Result<Option<Limbs>, ()> {
        let exprs = &self.body.exprs;
        let thir::ExprKind::Range {
            start,
            end,
            step,
            inclusive,
        } = exprs[range].kind
        else {
            return Ok(None);
        };
        if exprs[start].is_invalid() || exprs[end].is_invalid() {
            return Err(());
        }
        let semantic_types::Type::Integer(integer) = self.checker.tables.types[element] else {
            return Ok(None);
        };
        let number = |id: Id<thir::Expr>| match &exprs[id].kind {
            thir::ExprKind::Constant(constant::Value::Integer(value)) => Some(value),
            _ => None,
        };
        let (Some(first), Some(last), Some(by)) = (number(start), number(end), number(step)) else {
            return Ok(None);
        };
        integer
            .range_count(first, last, by, inclusive)
            .map(Some)
            .ok_or(())
    }
}

/// A folded range stores distance instead of its original bounds.
pub(crate) fn constant_range_count(
    integer: semantic_types::Integer,
    range: &constant::Value,
) -> Option<Limbs> {
    let constant::Value::Aggregate(fields) = range else {
        unreachable!("a constant range holds its walk")
    };
    use model::semantic_types::ranges::field;
    let (
        constant::Value::Integer(distance),
        constant::Value::Integer(step),
        constant::Value::Bool(inclusive),
    ) = (
        &fields[field::LEFT],
        &fields[field::STEP],
        &fields[field::INCLUSIVE],
    )
    else {
        unreachable!("the shape of a checked range matches its walk")
    };
    integer.count_over(distance, step, *inclusive)
}

#[cfg(test)]
mod tests {
    //! Checking ranges: a loop over a range takes its ends' type, and its step.

    use crate::core::testing;

    /// A range's literal start takes the end's type; its variables are
    /// declared in the body. Its step is the ends' type made unsigned, 1
    /// when not written.
    #[test]
    fn loops() {
        let (bodies, reported) = testing::bodies(
            "fn f(n: i64) {
                for i in 0..n { let j = i; }
                for 0..3 { }
                for k in 1..=n { }
                for i, m in n..0:2 { }
            }",
        );
        assert!(reported.is_empty(), "{reported:?}");
        assert_eq!(
            bodies,
            ["    for i.1 in 0:i64..n.0 by 1:u64 {
        let j.2 = i.1
    }
    for 0:i32..3:i32 by 1:u32 {
    }
    for k.3 in 1:i64..=n.0 by 1:u64 {
    }
    for i.4, m.5 in n.0..0:i64 by 2:u64 {
    }
"]
        );
    }
}
