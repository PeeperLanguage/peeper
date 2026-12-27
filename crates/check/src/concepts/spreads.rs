//! A spread supplies elements to an array or a variadic argument list.
//! Check the operand once. A call can lend it directly before asking for a count.

use arena::Id;
use diagnostics::Diagnostic;
use model::semantic_types::Conversion;
use model::semantic_types::Type;
use model::semantic_types::TypeId;
use model::thir::Expr;
use model::thir::ExprKind;
use source::Span;
use tree::ast;
use tree::operators::Precedence;

use crate::builder;
use crate::expression::entries::EntryCount;

/// A lone spread of either type goes through the parameter's normal borrow check.
pub(crate) fn by_reference(source: &Type) -> bool {
    matches!(source, Type::Slice { .. } | Type::Reference { .. })
}

impl builder::ThirBuilder<'_, '_, '_> {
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
        let span = self.checker.module().ast.exprs.span(values);
        let mut inferred = TypeId::INVALID;
        let checked = self.check_for_evaluation(|builder| {
            let operand = builder.check_expr(values, hint);
            inferred = operand.ty;
            operand
        });
        let checked = match checked {
            Ok(value)
                if value.ty != inferred
                    && matches!(self.evaluation, builder::Evaluation::Unplaced(_)) =>
            {
                // A blocked operand can still require a length in the caller.
                let failed = self.body.add(value, span);
                self.failed_expr(inferred, &[failed.into()])
            }
            Ok(value) => value,
            Err(_) => Expr::INVALID,
        };
        self.body.add(checked, span)
    }

    /// The first spread can supply the element type. Later spreads must
    /// supply the same type, unless a generic copy still has to decide.
    pub(crate) fn count_spread(
        &mut self,
        spread: Id<Expr>,
        element: &mut Option<TypeId>,
        entry: Span,
        demand: bool,
    ) -> Option<EntryCount> {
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
                return Some(length.map_or(EntryCount::per_copy(), EntryCount::known));
            }
            Type::Slice {
                mutable,
                element: from,
            } if gives(from) => {
                return self.check_slice_spread(spread, from, mutable, entry);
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
            // A slice supplies no length and its elements can only be copied.
            _ => source.elements().is_some_and(|(from, _)| {
                types.direct_conversion(from, element) == Conversion::Same
                    && (!borrowed || (destination.is_some() && types.is_copy(from)))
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
