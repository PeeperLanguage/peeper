//! Array literals and variadic calls check their entries in source order.
//! A value contributes one element. A spread supplies its own count.

use std::num::NonZeroU32;
use std::ops::ControlFlow;

use arena::Id;
use ids::DefId;
use model::semantic_types::{Type, TypeId};
use model::thir::Expr;
use source::Span;
use tree::ast;

use super::expected::TypeContext;
use crate::core::builder;
use crate::core::concepts::spreads::SpreadPeers;

pub(crate) enum EntryTarget {
    Array {
        element: Option<TypeId>,
        length: Option<(TypeId, u64)>,
    },
    Variadic {
        element: TypeId,
        parameter: TypeId,
        function: Option<DefId>,
    },
}

/// The part of a length known now, plus entries counted later. Keep the
/// first dynamic spread so the consumer can explain why it needs a length.
#[derive(Clone, Copy)]
pub(crate) struct EntryCount {
    pub(crate) known: u128,
    pub(crate) later: Option<(Span, &'static str)>,
    pub(crate) per_copy: bool,
}

impl EntryCount {
    fn plus(self, extra: Self) -> Self {
        Self {
            known: self.known + extra.known,
            later: self.later.or(extra.later),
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
    /// A lone slice can be passed at its own span. Otherwise build the array
    /// at the literal or call site, with one count for each entry.
    pub(crate) fn check_entries(
        &mut self,
        entries: impl ExactSizeIterator<Item = (Id<ast::Expr>, Option<Expr>)>,
        target: EntryTarget,
        span: Span,
    ) -> (Expr, Span) {
        let (expected, length, lend_to) = match target {
            EntryTarget::Array { element, length } => (element, length, None),
            EntryTarget::Variadic {
                element, parameter, ..
            } => (
                Some(element),
                None,
                (entries.len() == 1).then_some(parameter),
            ),
        };
        let destination = length.map(|(ty, _)| ty).or(lend_to);
        let infer_length = length.is_none();
        let tree = &self.checker.module().ast;
        let mut element = expected;
        let mut scalar_peer = None;
        let mut peers = (expected == Some(TypeId::INVALID)).then(SpreadPeers::default);
        let mut parts: Vec<NonZeroU32> = if lend_to.is_some() {
            Vec::new()
        } else {
            Vec::with_capacity(entries.len())
        };
        let mut total = Some(EntryCount::known(0));
        for (entry, early) in entries {
            let (part, count) = if let ast::Expr::Spread(values) = tree.exprs[entry] {
                let input = tree.unparenthesized(values);
                let span = tree.exprs.span(entry);
                let mut check = |builder: &mut Self| {
                    let operand =
                        builder.spread_operand(input, element, peers.as_ref(), infer_length);
                    target.record_spread(
                        builder.checker,
                        span,
                        tree.exprs.span(values),
                        operand.ty,
                    );
                    builder.check_spread(
                        (input, operand),
                        span,
                        &mut element,
                        peers.as_mut(),
                        infer_length,
                        lend_to,
                    )
                };
                let spread = if infer_length {
                    let (spread, calls) = self.check_before_demand(check);
                    self.defer_calls(calls);
                    spread
                } else {
                    check(self)
                };
                match spread {
                    ControlFlow::Break(loan) => return (loan, tree.exprs.span(input)),
                    ControlFlow::Continue(Some(part)) => part,
                    ControlFlow::Continue(None) => {
                        total = None;
                        continue;
                    }
                }
            } else if element == Some(TypeId::INVALID) {
                (
                    self.check_unknown_entry(entry, early, &mut scalar_peer),
                    EntryCount::known(1),
                )
            } else {
                let value = match early {
                    Some(value) => self.body.add(value, tree.exprs.span(entry)),
                    None => self.add_expr(entry, element),
                };
                // The first value decides the element type: it must be one.
                if element.is_none() && self.reports_no_value(value, "hold") {
                    element = Some(TypeId::INVALID);
                    total = None;
                    continue;
                }
                let found = self.body.exprs[value].ty;
                let element = *element.get_or_insert(found);
                if found != element {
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
        if let Some(peers) = peers {
            peers.finish(self.checker);
        }
        // A spread can constrain its neighbors without resolving the caller's type.
        let value = match target {
            EntryTarget::Array { length, .. } => {
                self.finish_array_literal(&parts, expected.or(element), length, total, span)
            }
            EntryTarget::Variadic {
                element, parameter, ..
            } => self.pack_variadic(&parts, element, parameter, total, span),
        };
        (value, span)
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
        let checked = early.unwrap_or_else(|| self.check_expr(entry, TypeContext::Unknown));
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
