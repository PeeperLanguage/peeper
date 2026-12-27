//! Ranges: the checker's file for `a..b`, `a..=b`, `a..b:step`, and `..b` or
//! `a..` before a `]`, as the parser reads them. A range value is checked into
//! the built-in type `range[T]`, so the phases after it know nothing of this
//! file.

use crate::builder;
use crate::expression::entries::EntryCount;
use crate::expression::unsuffixed_literal;
use arena::Id;
use bigint::Limbs;
use mir::constant;
use model::semantic_types;
use model::thir;
use source::Span;
use tree::ast;

/// The step of a range, written `step` or else 1 at `range_span`, of
/// the range type's step type `step_type` (`Types::range`), and not a
/// constant zero. With an invalid `step_type`, after an error in the
/// ends, it is checked only for its own errors.
fn check_range_step(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    step: Option<Id<ast::Expr>>,
    step_type: semantic_types::TypeId,
    range_span: Span,
) -> Id<thir::Expr> {
    let Some(step) = step else {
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
        semantic_types::TypeId::INVALID => builder.add_expr(step, None),
        ty => builder.add_required(step, ty),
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
    expected: Option<semantic_types::TypeId>,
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
    let hint = expected.and_then(|ty| match builder.checker.tables.types[ty] {
        semantic_types::Type::Range { element, .. } => Some(element),
        semantic_types::Type::Invalid => Some(ty),
        _ => None,
    });
    let (start, end, element) = builder.check_range_ends(start, end, hint);
    let ty = builder.checker.range_type(element, span);
    // A range of an open type has the step each copy finds.
    let types = &builder.checker.tables.types;
    let step_type = match types[ty] {
        semantic_types::Type::Range { element } if !types.is_open(element) => {
            types.range_step(element)
        }
        _ => semantic_types::TypeId::INVALID,
    };
    let step = check_range_step(builder, step, step_type, span);
    if ty == semantic_types::TypeId::INVALID {
        return builder.failed_expr(ty, &[start.into(), end.into(), step.into()]);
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
    pub(crate) fn check_range_ends(
        &mut self,
        start: Id<ast::Expr>,
        end: Id<ast::Expr>,
        hint: Option<semantic_types::TypeId>,
    ) -> (Id<thir::Expr>, Id<thir::Expr>, semantic_types::TypeId) {
        let tree = &self.checker.module().ast;
        let (written, second) = if unsuffixed_literal(tree, start).is_some() {
            (end, start)
        } else {
            (start, end)
        };
        let first = self.add_expr(written, hint);
        let mut ty = self.body.exprs[first].ty;
        // Only a type a range holds is given to the other end: matching it
        // to one the range rejects would blame that end too.
        let second = if !self.checker.tables.types.range_holds(ty) {
            self.add_expr(second, hint)
        } else if hint == Some(semantic_types::TypeId::INVALID) {
            let checked = self.check_expr(second, hint);
            let (checked, shared) = self.check_peer(written, ty, second, checked);
            ty = shared;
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

    /// A written length allows a runtime count. Otherwise the range must
    /// give the array its size even when its other elements are runtime values.
    pub(crate) fn count_range_spread(
        &mut self,
        spread: Id<thir::Expr>,
        element: semantic_types::TypeId,
        entry: Span,
        infer_length: bool,
    ) -> Option<EntryCount> {
        let span = self.body.exprs.span(spread);
        let exprs = &self.body.exprs;
        let constant = |id: Id<thir::Expr>| match &exprs[id].kind {
            thir::ExprKind::Constant(constant::Value::Integer(limbs)) => Some(limbs),
            _ => None,
        };
        // Its end was reported, or can fit the type that is not known.
        if let thir::ExprKind::Range { start, end, .. } = exprs[spread].kind
            && (exprs[start].is_invalid() || exprs[end].is_invalid())
        {
            return None;
        }
        let semantic_types::Type::Integer(integer) = self.checker.tables.types[element] else {
            return Some(EntryCount::per_copy());
        };
        let mut capture_uses = None;
        let count = if let thir::ExprKind::Range {
            start,
            end,
            step,
            inclusive,
        } = exprs[spread].kind
            && let (Some(first), Some(last), Some(by)) =
                (constant(start), constant(end), constant(step))
        {
            integer.range_count(first, last, by, inclusive)? // zero step was reported
        } else {
            if !matches!(exprs[spread].kind, thir::ExprKind::Constant(_)) {
                let reason = "the array length depends on this range";
                if !infer_length {
                    return Some(EntryCount::later(entry, reason));
                }
                let (value, uses) =
                    self.known_constant(self.body.exprs[spread].clone(), span, reason)?;
                capture_uses = uses;
                let semantic_types::CheckedConstant::Known(value) = value else {
                    return Some(EntryCount::per_copy());
                };
                // Lower the result once, keeping any moves and borrows from evaluation.
                self.body.exprs[spread].kind = thir::ExprKind::Constant(value.value);
            }
            let thir::ExprKind::Constant(constant::Value::Aggregate(fields)) =
                &self.body.exprs[spread].kind
            else {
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
            integer.count_over(distance, step, *inclusive)?
        };
        if !self.checker.length_fits(count.as_slice(), span) {
            return None;
        }
        if let Some(uses) = capture_uses {
            let block = self.add_block(span, |builder| {
                vec![builder.body.add(thir::Stmt::Expression(uses), span)]
            });
            // Keep the spread's ID. Its array may already hold it.
            let value = &mut self.body.exprs[spread];
            let kind = std::mem::replace(&mut value.kind, thir::ExprKind::Block(block));
            let tail = thir::Expr { ty: value.ty, kind };
            self.body.blocks[block].tail = Some(self.body.add(tail, span));
        }
        Some(EntryCount::known(count.as_slice()[0])) // it fits a `usize`
    }
}

#[cfg(test)]
mod tests {
    //! Checking ranges: a loop over a range takes its ends' type, and its step.

    use crate::testing;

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
