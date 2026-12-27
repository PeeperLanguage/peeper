//! Context for literals, strings and `none`. Arrays and variadic calls
//! share the same walk over values and spreads.

use std::num::NonZeroU32;

use arena::Id;
use diagnostics::Diagnostic;
use mir::constant;
use model::editor_facts::FactKind;
use model::semantic_types::Conversion;
use model::semantic_types::Type;
use model::semantic_types::TypeId;
use model::semantic_types::Types;
use model::thir::Expr;
use model::thir::ExprKind;
use source::Span;
use tree::ast;
use tree::operators::Precedence;

use crate::builder;
use crate::concepts::slices;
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

/// A literal can fill nested optionals and takes a distinct type's storage
/// type. Converting that value to the distinct type still requires a cast.
pub(super) fn literal_target(types: &Types, mut ty: TypeId) -> TypeId {
    loop {
        let owner = types.identity(ty);
        let Type::Optional { value } = *owner else {
            return owner.underlying().unwrap_or(ty);
        };
        ty = value;
    }
}

pub(super) fn none_value(types: &Types, ty: TypeId) -> Option<Expr> {
    let kind = match types.identity(ty) {
        Type::RawPointer { .. } => ExprKind::Constant(constant::Value::Null),
        Type::Optional { .. } => ExprKind::Variant {
            case: model::layout::OPTIONAL_NONE,
            payload: None,
        },
        _ => return None,
    };
    Some(Expr { ty, kind })
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// The string literal at `span`, a `&str` or with its `c` a `&cstr` (`ty`):
    /// its bytes.
    pub(crate) fn string_literal(&mut self, span: Span, ty: TypeId) -> Expr {
        self.checker.record(span, FactKind::Literal(ty));
        let bytes = literal::value(self.checker.module().ast.file.slice(span));
        Expr {
            ty,
            kind: ExprKind::Constant(constant::Value::Bytes(bytes.into())),
        }
    }

    pub(crate) fn check_none(&mut self, span: Span, expected: Option<TypeId>) -> Expr {
        match expected {
            Some(TypeId::INVALID) => Expr::INVALID,
            Some(ty) => {
                if let Some(value) = none_value(&self.checker.tables.types, ty) {
                    return value;
                }
                let message = format!(
                    "mismatched types: expected `{}`, found `none`",
                    self.checker.type_text(ty)
                );
                self.checker
                    .error(diagnostics::TYPE_MISMATCH, message, span);
                Expr::INVALID
            }
            None => {
                let message =
                    "`none` needs its type from where it is used: write `let p: ?T = none`";
                self.checker.error(diagnostics::MISSING_TYPE, message, span);
                Expr::INVALID
            }
        }
    }

    /// A missing element type is inferred from the first entry. An invalid
    /// one still checks each entry for its own errors. `alone_in` identifies
    /// the one argument that could be lent directly to a variadic parameter.
    pub(crate) fn check_entries(
        &mut self,
        entries: impl Iterator<Item = (Id<ast::Expr>, Option<Expr>)>,
        element: Option<TypeId>,
        alone_in: Option<TypeId>,
        infer_length: bool,
    ) -> (Vec<NonZeroU32>, Option<EntryCount>, Option<TypeId>) {
        let tree = &self.checker.module().ast;
        let mut element = element;
        let unknown = element == Some(TypeId::INVALID);
        let mut peer = None;
        let mut parts: Vec<NonZeroU32> = Vec::with_capacity(entries.size_hint().0);
        let mut total = Some(EntryCount::known(0));
        for (entry, early) in entries {
            let (part, count) = if let ast::Expr::Spread(values) = tree.exprs[entry] {
                let demand = infer_length && self.in_constant;
                let values = tree.unparenthesized(values);
                let spread = self.add_spread(values, element, demand);
                let Some(checked) =
                    self.count_spread(spread, &mut element, tree.exprs.span(entry), demand)
                else {
                    total = None;
                    continue;
                };
                checked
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
                    let coerced = self.coerce(checked, entry, element).unwrap_or_else(
                        |(mismatch, conversion)| {
                            let types = &self.checker.tables.types;
                            let viewed = match types[found] {
                                Type::Reference { target, .. } => target,
                                _ => found,
                            };
                            let holds_elements =
                                types[viewed].elements().is_some_and(|(from, _)| {
                                    types.direct_conversion(from, element) == Conversion::Same
                                });
                            let mismatch = if holds_elements {
                                self.help_spread(mismatch, entry, value, alone_in)
                            } else {
                                self.help_cast(mismatch, entry, conversion, element)
                            };
                            self.checker.report(mismatch);
                            Expr::INVALID
                        },
                    );
                    self.body.exprs[value] = coerced;
                }
                (value, EntryCount::known(1))
            };
            // Each count fits a `usize`, so their sum fits a `u128`.
            total = total.map(|total| EntryCount {
                known: total.known + count.known,
                later: total.later.or(count.later),
                per_copy: total.per_copy || count.per_copy,
            });
            parts.push(part.into());
        }
        (parts, total, element)
    }

    /// A spread can move an array or lend its elements for writing. Only
    /// offer an automatic edit when it preserves the caller's access.
    fn help_spread(
        &self,
        mismatch: Diagnostic,
        written: Id<ast::Expr>,
        value: Id<Expr>,
        alone_in: Option<TypeId>,
    ) -> Diagnostic {
        let types = &self.checker.tables.types;
        let spread = "add `...` to spread its values";
        // `...` takes the whole expression before it, so nothing is wrapped.
        let Some(fixes) = self.append_fixes(written, "...", Precedence::Lowest) else {
            return mismatch;
        };
        let found = self.body.exprs[value].ty;
        if let Type::Reference { .. } = types[found] {
            let lends = alone_in.is_some_and(|parameter| {
                types.direct_conversion(found, parameter) == Conversion::Reborrow
            });
            return if lends {
                mismatch.help(spread, fixes)
            } else {
                mismatch
            };
        }
        let Some(parameter) = alone_in else {
            return mismatch.guess(spread, fixes);
        };
        let writes = types[parameter].borrows() == Some(true);
        match (&types[found], writes) {
            (Type::Slice { mutable: false, .. }, true) => mismatch,
            (Type::Slice { .. }, _) => mismatch.help(spread, fixes),
            (_, false) if types.is_copy(found) => mismatch.help(spread, fixes),
            (_, false) => mismatch.guess(spread, fixes),
            (_, true) => {
                let (start, decider) = self.place_root(value);
                let writable = match (decider, &self.body.exprs[start].kind) {
                    (Some(decider), _) => self.writes_through(self.body.exprs[decider].ty),
                    (None, &ExprKind::Variable(variable)) => self.body.variables[variable].mutable,
                    (None, _) => return mismatch.help(spread, fixes),
                };
                if !writable {
                    return mismatch.guess(spread, fixes);
                }
                let tree = &self.checker.module().ast;
                let span = tree.exprs.span(written);
                let lend = (self.checker).fix(span, format!("&mut {}...", tree.file.slice(span)));
                mismatch.help("add `&mut` and `...` to write to it", vec![lend])
            }
        }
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

    pub(crate) fn add_spread(
        &mut self,
        values: Id<ast::Expr>,
        element: Option<TypeId>,
        demand: bool,
    ) -> Id<Expr> {
        // Only an integer element has ranges, whose ends then take its type.
        let hint = element.and_then(|element| match element {
            TypeId::INVALID => Some(element),
            _ => self.checker.tables.types.range(element),
        });
        if !demand {
            return self.add_expr(values, hint);
        }
        // An inferred length may need the value before the outer constant finishes.
        let checked = self.check_for_evaluation(|builder| builder.check_expr(values, hint));
        self.body
            .add(checked, self.checker.module().ast.exprs.span(values))
    }

    /// The first spread can supply the element type. Later spreads must
    /// supply the same type, unless a generic copy still has to decide.
    pub(crate) fn count_spread(
        &mut self,
        spread: Id<Expr>,
        element: &mut Option<TypeId>,
        entry: Span,
        demand: bool,
    ) -> Option<(Id<Expr>, EntryCount)> {
        let ty = self.body.exprs[spread].ty;
        let types = &self.checker.tables.types;
        let mut gives = |from| {
            let Some(to) = *element else {
                *element = Some(from);
                return true;
            };
            to == TypeId::INVALID
                || matches!(
                    types.direct_conversion(from, to),
                    Conversion::Same | Conversion::Undecided
                )
        };
        let source = &types[ty];
        match *source {
            Type::Array { element: from, .. } if gives(from) => {
                let length = source.elements().and_then(|(_, length)| length);
                let count = length.map_or(EntryCount::per_copy(), EntryCount::known);
                return Some((spread, count));
            }
            Type::Slice {
                mutable,
                element: from,
            } if gives(from) => {
                let count = slices::check_slice_spread(self, spread, from, mutable, entry)?;
                return Some((spread, count));
            }
            Type::Range { element: from } if gives(from) => {
                return self.count_range_spread(spread, from, entry, demand);
            }
            _ => {}
        }
        let element = *element.get_or_insert(TypeId::INVALID);
        if matches!(source, Type::Invalid) {
            return None;
        }
        if source.is_decided_per_copy() {
            return Some((spread, EntryCount::per_copy()));
        }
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
        let span = self.body.exprs.span(spread);
        self.checker
            .error(diagnostics::TYPE_MISMATCH, message, span);
        None
    }
}
