//! A spread supplies elements to an array or a variadic argument list.
//! Check the operand once. A call can lend it directly before asking for a count.

use std::ops::ControlFlow;

use crate::observe::FactKind;
use arena::Id;
use diagnostics::Diagnostic;
use diagnostics::fix::Confidence;
use model::semantic_types::{CheckedConstant, Collection, Conversion, Type, TypeId};
use model::thir::{Expr, ExprKind, Stmt};
use source::Span;
use tree::ast;
use tree::operators::Precedence;

use crate::Checker;
use crate::core::builder;
use crate::core::concepts::ranges;
use crate::core::expression::entries::{EntryCount, EntryTarget};
use crate::core::expression::expected::TypeContext;

/// A lone spread of either type goes through the parameter's normal borrow check.
fn by_reference(source: &Type) -> bool {
    matches!(source, Type::Slice { .. } | Type::Reference { .. })
}

/// When two concrete spreads disagree, they explain the problem better
/// than a range whose width is still unknown.
#[derive(Default)]
pub(crate) struct SpreadPeers {
    range: Option<Span>,
    non_integer: Option<(Span, TypeId)>,
    mismatch_reported: bool,
}

impl SpreadPeers {
    pub(crate) fn finish(self, checker: &mut Checker<'_, '_>) {
        if let (Some(range), Some((values, ty))) = (self.range, self.non_integer)
            && !self.mismatch_reported
        {
            let owner = checker.current_declaration();
            let found = checker.type_text(ty);
            let error = Diagnostic::new(
                diagnostics::TYPE_MISMATCH,
                format!("a range supplies integers, but this spread supplies `{found}`"),
            )
            .label(owner, values, "")
            .label(owner, range, "both spreads must supply the same type");
            checker.report(error);
        }
    }
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// A lone loan completes the argument list without packing an array.
    pub(crate) fn check_spread(
        &mut self,
        (values, written): (Id<ast::Expr>, Span),
        entry: Span,
        element: &mut Option<TypeId>,
        peers: Option<&mut SpreadPeers>,
        target: &EntryTarget,
        lend_to: Option<TypeId>,
    ) -> ControlFlow<Expr, Option<(Id<Expr>, EntryCount)>> {
        // A conflicting peer (e.g. [1]bool) cannot choose the width of 0..3.
        let types = &mut self.checker.tables.types;
        let hint = TypeContext::Infer(match element.and_then(|ty| types.range(ty)) {
            None if *element == Some(TypeId::INVALID) || peers.is_some() => {
                types.range(TypeId::UNDECIDED)
            }
            other => other,
        });
        let span = self.checker.module().ast.exprs.span(values);
        let infer_length = target.length().is_none();
        let operand = if infer_length {
            self.check_for_evaluation(|builder| builder.check_expr(values, hint))
                .unwrap_or_else(|value| {
                    // A bad entry can still establish the array's element type and size.
                    let ty = value.ty;
                    let failed = self.body.add(value, span);
                    self.body.failed_expr(ty, &[failed.into()])
                })
        } else {
            self.check_expr(values, hint)
        };
        let fact = match *target {
            EntryTarget::Array(_) => FactKind::SpreadEntry {
                values: written,
                ty: operand.ty,
            },
            EntryTarget::Variadic {
                parameter,
                function,
            } => FactKind::SpreadArgument {
                function,
                parameter,
            },
        };
        self.checker.record(entry, fact);
        if let Some(parameter) = lend_to
            && by_reference(&self.checker.tables.types[operand.ty])
        {
            return ControlFlow::Break(self.require(operand, values, parameter));
        }
        let ty = operand.ty;
        let spread = self.body.add(operand, span);
        let types = &self.checker.tables.types;
        let source = &types[ty];
        let Some((from, collection)) = source.collection() else {
            let target = *element.get_or_insert(TypeId::INVALID);
            if source.is_decided_per_copy() {
                return ControlFlow::Continue(Some((spread, EntryCount::per_copy())));
            }
            if !matches!(source, Type::Invalid) {
                self.report_bad_spread(ty, target, span);
            }
            return ControlFlow::Continue(None);
        };

        let mismatch = element.filter(|&to| {
            to != TypeId::INVALID
                && !matches!(
                    types.direct_conversion(from, to),
                    Conversion::Same | Conversion::Undecided
                )
        });
        if element.is_none() || (*element == Some(TypeId::INVALID) && !types.is_open(from)) {
            *element = Some(from);
        }
        let needs_count = mismatch.is_none() || peers.is_some();
        if let Some(peers) = peers {
            peers.mismatch_reported |= mismatch.is_some();
            if matches!(collection, Collection::Range) {
                peers.range.get_or_insert(span);
            } else if from != TypeId::INVALID && !types[from].can_be_integer() {
                peers.non_integer.get_or_insert((span, from));
            }
        }

        // A bad element type in an incomplete call can still supply a length.
        let count = if needs_count {
            match collection {
                Collection::Fixed(length) => Some(
                    length
                        .known_length()
                        .map_or(EntryCount::per_copy(), EntryCount::known),
                ),
                Collection::Slice { mutable } => {
                    self.check_slice_spread(spread, from, mutable, entry, infer_length)
                }
                Collection::Range => self.count_range_spread(spread, from, entry, infer_length),
            }
        } else {
            None
        };
        if let Some(target) = mismatch {
            self.report_bad_spread(ty, target, span);
        }
        ControlFlow::Continue(count.map(|count| (spread, count)))
    }

    fn report_bad_spread(&mut self, ty: TypeId, element: TypeId, span: Span) {
        let message = if element == TypeId::INVALID {
            let found = self.checker.type_text(ty);
            format!("`...` here spreads a range, an array or a slice, found `{found}`")
        } else {
            let (expected, found) = self.checker.type_texts(element, ty);
            format!(
                "`...` here spreads a range, an array or a slice of `{expected}`, \
                 found `{found}`"
            )
        };
        self.checker
            .error(diagnostics::TYPE_MISMATCH, message, span);
    }

    /// A spread copies elements out of a slice. It cannot move them.
    fn check_slice_spread(
        &mut self,
        spread: Id<Expr>,
        element: TypeId,
        mutable: bool,
        entry: Span,
        infer_length: bool,
    ) -> Option<EntryCount> {
        let span = self.body.exprs.span(spread);
        if !self.checker.tables.types.is_copy(element) {
            let owner = self.checker.current_declaration();
            let slice_text = self.checker.type_text(self.body.exprs[spread].ty);
            let element_text = self.checker.type_text(element);
            let diagnostic = Diagnostic::new(
                diagnostics::PARTIAL_MOVE,
                "cannot move an element out of a slice",
            )
            .label(
                owner,
                span,
                format!(
                    "`...` copies each element of this `{slice_text}`, and \
                     `{element_text}` moves"
                ),
            );
            self.checker.report(diagnostic);
            return None;
        }
        let count = self.slice_spread_count(spread, entry, infer_length)?;
        // Spreading reads the elements. A mutable slice in a place stays usable.
        if mutable && self.reads_a_place(spread) {
            let shared = (self.checker.tables.types).intern(Type::Slice {
                mutable: false,
                element,
            });
            let reference = self.body.exprs[spread].clone();
            self.body.exprs[spread] = self.reborrow(reference, span, shared);
        }
        Some(count)
    }

    fn slice_spread_count(
        &mut self,
        spread: Id<Expr>,
        entry: Span,
        infer_length: bool,
    ) -> Option<EntryCount> {
        let value = &self.body.exprs[spread];
        if let Some(length) = self.stored_length(value) {
            return Some(EntryCount::known(length));
        }
        let later = EntryCount::later(entry, "a slice's type does not specify its length");
        let reason = "the array length depends on this slice";
        match value.kind {
            ExprKind::Temporary { value, .. } | ExprKind::Borrow(value) => {
                source::grow_stack(|| self.slice_spread_count(value, entry, infer_length))
            }
            ExprKind::Slice {
                array,
                start,
                end,
                inclusive,
            } => {
                // Only an omitted upper bound needs a count from the backing view.
                let viewed = self.body.exprs[array].ty;
                let mut length = self.stored_length(&self.body.exprs[array]);
                if end.is_none() && length.is_none() {
                    let count =
                        source::grow_stack(|| self.slice_spread_count(array, entry, infer_length))?;
                    if count.later.is_some() || count.per_copy {
                        return Some(count);
                    }
                    length = Some(count.known as u64);
                }
                let mut ends = [start, end];
                if infer_length {
                    for bound in ends.iter_mut().flatten() {
                        *bound = self.fold_for_length(*bound, reason)?;
                    }
                }
                let span = self.body.exprs.span(spread);
                let positions =
                    self.checked_slice_positions(viewed, length, ends, inclusive, span)?;
                Some(match positions {
                    [Some(first), Some(last)] => EntryCount::known(last - first),
                    _ if infer_length => EntryCount::per_copy(),
                    _ => later,
                })
            }
            ExprKind::Variable(_) => Some(later),
            _ => {
                if !infer_length {
                    return Some(later);
                }
                let folded = self.fold_for_length(spread, reason)?;
                Some(
                    self.stored_length(&self.body.exprs[folded])
                        .map_or(EntryCount::per_copy(), EntryCount::known),
                )
            }
        }
    }

    /// A written destination can check its size at runtime. Inference needs
    /// the count now, even when the other entries are runtime values.
    fn count_range_spread(
        &mut self,
        spread: Id<Expr>,
        element: TypeId,
        entry: Span,
        infer_length: bool,
    ) -> Option<EntryCount> {
        let span = self.body.exprs.span(spread);
        let count = if let Some(count) = self.literal_range_count(spread, element).ok()? {
            count
        } else {
            let Type::Integer(integer) = self.checker.tables.types[element] else {
                return Some(EntryCount::per_copy());
            };
            let reason = "the array length depends on this range";
            if !infer_length && !matches!(self.body.exprs[spread].kind, ExprKind::Constant(_)) {
                return Some(EntryCount::later(entry, reason));
            }
            let folded = self.fold_for_length(spread, reason)?;
            let ExprKind::Constant(value) = &self.body.exprs[folded].kind else {
                return Some(EntryCount::per_copy());
            };
            ranges::constant_range_count(integer, value)?
        };
        if !self.checker.length_fits(count.as_slice(), span) {
            return None;
        }
        Some(EntryCount::known(count.as_slice()[0]))
    }

    /// Keep the evaluated value instead of running the operand twice. When
    /// evaluation used other variables, their moves and loans run before it.
    fn fold_for_length(&mut self, operand: Id<Expr>, reason: &str) -> Option<Id<Expr>> {
        let value = &self.body.exprs[operand];
        if matches!(value.kind, ExprKind::Constant(_)) {
            return Some(operand);
        }
        let span = self.body.exprs.span(operand);
        let value = self.finish_calls(value.clone(), span);
        let (constant, uses) = self.known_constant(value, span, reason)?;
        let CheckedConstant::Known(value) = constant else {
            return Some(operand);
        };
        let kind = ExprKind::Constant(value.value);
        let Some(uses) = uses else {
            self.body.exprs[operand].kind = kind;
            return Some(operand);
        };
        let block = self.add_block(span, |builder| {
            vec![builder.body.add(Stmt::Expression(uses), span)]
        });
        let tail = self.body.add(Expr { ty: value.ty, kind }, span);
        self.body.blocks[block].tail = Some(tail);
        self.body.exprs[operand].kind = ExprKind::Block(block);
        Some(tail)
    }

    /// Prefer a spread to a cast when this entry can supply whole elements.
    /// A lone reference is lent directly, under the same rules as the call.
    pub(crate) fn help_spread(
        &mut self,
        (mismatch, conversion): (Diagnostic, Conversion),
        written: Id<ast::Expr>,
        value: Id<Expr>,
        element: TypeId,
        destination: Option<TypeId>,
    ) -> Diagnostic {
        let types = &self.checker.tables.types;
        let found = self.body.exprs[value].ty;
        let source = &types[found];
        let borrowed = by_reference(source);
        let writes = destination.and_then(|ty| types[ty].borrows());
        let fits = match destination {
            Some(to) if borrowed && writes.is_some() => {
                matches!(
                    types.direct_conversion(found, to),
                    Conversion::Same | Conversion::Reborrow
                )
            }
            // A packed slice must supply a count unless the destination sets one.
            _ => source.elements().is_some_and(|(from, _)| {
                types.direct_conversion(from, element) == Conversion::Same
                    && (!borrowed
                        || ((destination.is_some()
                            || self.stored_length(&self.body.exprs[value]).is_some())
                            && types.is_copy(from)))
            }),
        };
        if !fits {
            return self.help_cast(mismatch, written, conversion, element);
        }
        let spread = "add `...` to spread its values";
        // `...` takes the whole expression before it, so nothing is wrapped.
        let Some(fixes) = self.append_fixes(written, "...", Precedence::Lowest) else {
            return mismatch;
        };
        match writes {
            Some(mutable) if borrowed || (!mutable && types.is_copy(found)) => {
                mismatch.fix(spread, fixes, Confidence::Verify)
            }
            None | Some(false) => mismatch.fix(spread, fixes, Confidence::Manual),
            Some(true) => {
                let (_, Some(storage)) = self.place_root(value) else {
                    return mismatch.fix(spread, fixes, Confidence::Verify);
                };
                if !self.can_write(storage) {
                    return mismatch.fix(spread, fixes, Confidence::Manual);
                }
                let tree = &self.checker.module().ast;
                let span = tree.exprs.span(written);
                let lend = (self.checker).fix(span, format!("&mut {}...", tree.file.slice(span)));
                mismatch.fix(
                    "add `&mut` and `...` to write to it",
                    vec![lend],
                    Confidence::Verify,
                )
            }
        }
    }
}
