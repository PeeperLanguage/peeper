//! Array literals and variadic calls check their entries in source order.
//! A value contributes one element. A spread supplies its own count.

use std::num::NonZeroU32;

use arena::Id;
use model::semantic_types::Type;
use model::semantic_types::TypeId;
use model::thir::Expr;
use source::Span;
use tree::ast;

use crate::builder;
use crate::concepts::arrays::PendingRange;
use crate::expression::expected::Expected;

/// The part of a length known now, plus entries counted later. Keep the
/// first dynamic spread so the consumer can explain why it needs a length.
#[derive(Clone, Copy)]
pub(crate) struct EntryCount {
    pub(crate) known: u128,
    pub(crate) later: Option<(Span, &'static str)>,
    pub(crate) per_copy: bool,
}

impl EntryCount {
    /// Deferred spreads may finish after a later slice. Keep the first in source order.
    pub(crate) fn plus(self, extra: Self) -> Self {
        Self {
            known: self.known + extra.known,
            later: match (self.later, extra.later) {
                (Some((a, _)), Some((b, _))) if b.start < a.start => extra.later,
                _ => self.later.or(extra.later),
            },
            per_copy: self.per_copy || extra.per_copy,
        }
    }

    pub(crate) fn per_copy() -> EntryCount {
        EntryCount {
            per_copy: true,
            ..EntryCount::known(0)
        }
    }

    pub(crate) fn known(known: u64) -> EntryCount {
        EntryCount {
            known: u128::from(known),
            later: None,
            per_copy: false,
        }
    }

    pub(crate) fn later(entry: Span, reason: &'static str) -> EntryCount {
        EntryCount {
            later: Some((entry, reason)),
            ..EntryCount::known(0)
        }
    }
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// A missing element type is inferred from the first entry. An invalid
    /// one still checks each entry for its own errors. A destination supplies
    /// a fixed array length or accepts a lone variadic argument directly.
    pub(crate) fn check_entries(
        &mut self,
        entries: impl Iterator<Item = (Id<ast::Expr>, Option<Expr>)>,
        element: Option<TypeId>,
        destination: Option<TypeId>,
        infer_length: bool,
        mut pending: Option<&mut Vec<PendingRange>>,
    ) -> (Vec<NonZeroU32>, Option<EntryCount>, Option<TypeId>) {
        let tree = &self.checker.module().ast;
        let mut element = element;
        let unknown = element == Some(TypeId::INVALID);
        let mut peer = None;
        let mut parts: Vec<NonZeroU32> = Vec::with_capacity(entries.size_hint().0);
        let mut total = Some(EntryCount::known(0));
        for (entry, early) in entries {
            let (part, count) = if let ast::Expr::Spread(values) = tree.exprs[entry] {
                let demand =
                    infer_length && matches!(self.evaluation, builder::Evaluation::Constant);
                let values = tree.unparenthesized(values);
                let before = match &self.evaluation {
                    builder::Evaluation::Unplaced(work) => work.len(),
                    _ => 0,
                };
                let spread = self.add_spread(values, element, demand || pending.is_some());
                let Some(count) =
                    self.count_spread(spread, &mut element, tree.exprs.span(entry), demand)
                else {
                    total = None;
                    continue;
                };
                if let Some(later) = &mut pending
                    && let builder::Evaluation::Unplaced(work) = &mut self.evaluation
                    && let Some((span, _)) = count.later
                    && matches!(
                        self.checker.tables.types[self.body.exprs[spread].ty],
                        Type::Range { .. }
                    )
                {
                    later.push(PendingRange {
                        spread,
                        entry: span,
                        nested: work.split_off(before),
                    });
                    (spread, EntryCount::known(0))
                } else {
                    (spread, count)
                }
            } else if unknown {
                parts.push(self.check_unknown_entry(entry, early, &mut peer).into());
                continue;
            } else {
                let hint = element.filter(|&ty| ty != TypeId::INVALID);
                let value = match early {
                    Some(value) => self.body.add(value, tree.exprs.span(entry)),
                    None => self.add_expr(entry, hint),
                };
                // The first value decides the element type: it must be one.
                if element.is_none() && self.reports_no_value(value, "hold") {
                    element = Some(TypeId::INVALID);
                    total = None;
                    continue;
                }
                let found = self.body.exprs[value].ty;
                let element = *element.get_or_insert(found);
                if hint.is_some() && found != element {
                    let checked = self.body.exprs[value].clone();
                    let coerced = self
                        .coerce(checked, entry, element)
                        .unwrap_or_else(|failure| {
                            let diagnostic =
                                self.help_spread(failure, entry, value, element, destination);
                            self.checker.report(diagnostic);
                            Expr::INVALID
                        });
                    self.body.exprs[value] = coerced;
                }
                (value, EntryCount::known(1))
            };
            // Each count fits a `usize`, so their sum fits a `u128`.
            total = total.map(|total| total.plus(count));
            parts.push(part.into());
        }
        (parts, total, element)
    }

    /// Different arrays can both become slices, and different structs can
    /// implement one interface. Only compare scalar peers without a target.
    fn check_unknown_entry(
        &mut self,
        entry: Id<ast::Expr>,
        early: Option<Expr>,
        peer: &mut Option<(Id<ast::Expr>, TypeId)>,
    ) -> Id<Expr> {
        let tree = &self.checker.module().ast;
        let checked = early.unwrap_or_else(|| self.check_expr(entry, Expected::Unknown));
        let ty = self.checker.tables.types.identity(checked.ty);
        let span = tree.exprs.span(entry);
        if !ty.is_number() && !matches!(ty, Type::Bool) {
            return self.body.add(checked, span);
        }
        let Some((first, ty)) = *peer else {
            *peer = Some((entry, checked.ty));
            return self.body.add(checked, span);
        };
        let (checked, shared) = self.check_peer(first, ty, entry, checked);
        if shared != ty {
            *peer = Some((entry, shared));
        }
        let value = self
            .coerce(checked, entry, shared)
            .unwrap_or_else(|(error, _)| {
                let owner = self.checker.current_declaration();
                self.checker.report(error.label(
                    owner,
                    tree.exprs.span(first),
                    "element type inferred here",
                ));
                Expr::INVALID
            });
        self.body.add(value, span)
    }
}
