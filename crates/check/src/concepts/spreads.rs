//! A spread supplies elements to an array or a variadic argument list.
//! Check the operand once. A call can lend it directly before asking for a count.

use std::ops::ControlFlow;

use arena::Id;
use diagnostics::Diagnostic;
use model::semantic_types::CheckedConstant;
use model::semantic_types::Collection;
use model::semantic_types::Conversion;
use model::semantic_types::Type;
use model::semantic_types::TypeId;
use model::thir::Expr;
use model::thir::ExprKind;
use model::thir::Stmt;
use source::Span;
use tree::ast;
use tree::operators::Precedence;

use crate::builder;
use crate::concepts::ranges;
use crate::expression::entries::EntryCount;

/// A lone spread of either type goes through the parameter's normal borrow check.
fn by_reference(source: &Type) -> bool {
    matches!(source, Type::Slice { .. } | Type::Reference { .. })
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// A lone loan completes the argument list without packing an array.
    pub(crate) fn check_spread(
        &mut self,
        values: Id<ast::Expr>,
        entry: Span,
        element: &mut Option<TypeId>,
        infer_length: bool,
        lend_to: Option<TypeId>,
    ) -> ControlFlow<Expr, Option<(Id<Expr>, EntryCount)>> {
        // Only an integer element has ranges, whose ends then take its type.
        let hint = element.and_then(|element| match element {
            TypeId::INVALID => Some(element),
            _ => self.checker.tables.types.range(element),
        });
        let span = self.checker.module().ast.exprs.span(values);
        let operand = if infer_length {
            self.check_for_evaluation(|builder| builder.check_expr(values, hint))
                .unwrap_or_else(|value| {
                    // A bad entry can still establish the array's element type and size.
                    let ty = value.ty;
                    let failed = self.body.add(value, span);
                    self.failed_expr(ty, &[failed.into()])
                })
        } else {
            self.check_expr(values, hint)
        };
        if let Some(parameter) = lend_to
            && by_reference(&self.checker.tables.types[operand.ty])
        {
            return ControlFlow::Break(self.require(operand, values, parameter));
        }
        let spread = self.body.add(operand, span);
        let count = self.count_spread(spread, element, entry, infer_length);
        ControlFlow::Continue(count.map(|count| (spread, count)))
    }

    /// The first spread can supply the element type. Later spreads must
    /// supply the same type, unless a generic copy still has to decide.
    fn count_spread(
        &mut self,
        spread: Id<Expr>,
        element: &mut Option<TypeId>,
        entry: Span,
        infer_length: bool,
    ) -> Option<EntryCount> {
        let ty = self.body.exprs[spread].ty;
        let types = &self.checker.tables.types;
        let source = &types[ty];
        if let Some((from, collection)) = source.collection()
            && element.is_none_or(|to| {
                to == TypeId::INVALID
                    || matches!(
                        types.direct_conversion(from, to),
                        Conversion::Same | Conversion::Undecided
                    )
            })
        {
            element.get_or_insert(from);
            return match collection {
                Collection::Fixed(length) => Some(
                    length
                        .known_length()
                        .map_or(EntryCount::per_copy(), EntryCount::known),
                ),
                Collection::Slice { mutable } => {
                    self.check_slice_spread(spread, from, mutable, entry, infer_length)
                }
                Collection::Range => self.count_range_spread(spread, from, entry, infer_length),
            };
        }
        let element = *element.get_or_insert(TypeId::INVALID);
        if matches!(source, Type::Invalid) {
            return None;
        }
        if source.is_decided_per_copy() {
            return Some(EntryCount::per_copy());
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
                mismatch.help(spread, fixes)
            }
            None | Some(false) => mismatch.guess(spread, fixes),
            Some(true) => {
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
}
