//! Slices in the checker: `&array[start..end]` and `&mut array[start..end]`,
//! a view of an array's or another slice's elements. The checker gives a
//! `Type::Slice` and an `ExprKind::Slice`, so the phases after it know
//! nothing of this file. Which values can be sliced, the dispatch decides
//! (`expression/places.rs`).

use crate::core::builder;
use arena::Id;
use model::semantic_types;
use model::thir;
use source::Span;
use tree::ast;

/// The slice, `&mut` when `mutable`, of the elements of `array`, a checked
/// array or slice in a place, from `start` up to `end`,
/// `..=` when `inclusive`, written as the range `range`: each end left out
/// or an integer, as an index is (`check_slice_ends`).
pub(crate) fn check_slice(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    mutable: bool,
    array: Id<thir::Expr>,
    (element, length): (semantic_types::TypeId, Option<u64>),
    [start, end]: [Option<Id<ast::Expr>>; 2],
    inclusive: bool,
    range: Id<ast::Expr>,
) -> thir::Expr {
    let viewed = builder.body.exprs[array].ty;
    let ends = check_slice_ends(builder, [start, end], inclusive, viewed, length, range);
    let Some([start, end]) = ends else {
        return thir::Expr::INVALID;
    };
    let slice =
        (builder.checker.tables.types).intern(semantic_types::Type::Slice { mutable, element });
    // A mutable slice can lend its elements even through an immutable binding.
    if !builder.checker.tables.types[viewed].is_decided_per_copy() {
        builder.check_lending(slice, array);
    }
    thir::Expr {
        ty: slice,
        kind: thir::ExprKind::Slice {
            array,
            start,
            end,
            inclusive,
        },
    }
}

/// The ends, each left out or written, of the slice of `viewed`, an
/// array type of `length` elements or a slice type (no `length`), by
/// the written range `range`, `..=` when `inclusive`: integers of one
/// type, `usize` for literals without a suffix. Ends known at compile
/// time must be inside the array, or fit a `usize` for a slice, and in
/// order when both are; `None` after an error.
fn check_slice_ends(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    ends: [Option<Id<ast::Expr>>; 2],
    inclusive: bool,
    viewed: semantic_types::TypeId,
    length: Option<u64>,
    range: Id<ast::Expr>,
) -> Option<[Option<Id<thir::Expr>>; 2]> {
    let usize = Some(builder.checker.tables.types.usize);
    let ends = match ends {
        [Some(start), Some(end)] => {
            let (start, end, _) = builder.check_range_ends(start, end, usize);
            [Some(start), Some(end)]
        }
        ends => ends.map(|end| end.map(|end| builder.add_expr(end, usize))),
    };
    for end in ends.into_iter().flatten() {
        builder.require_integer(end, "an index")?;
    }
    let at = builder.checker.module().ast.exprs.span(range);
    builder.checked_slice_positions(viewed, length, ends, inclusive, at)?;
    Some(ends)
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// An inferred length can make a computed bound known after the initial check.
    pub(crate) fn checked_slice_positions(
        &mut self,
        viewed: semantic_types::TypeId,
        length: Option<u64>,
        ends: [Option<Id<thir::Expr>>; 2],
        inclusive: bool,
        at: Span,
    ) -> Option<[Option<u64>; 2]> {
        let positions =
            self.body
                .slice_positions(&self.checker.tables.types, ends, inclusive, length);
        let written = self.checker.module().ast.file.slice(at);
        let message = match positions {
            None => {
                let name = self.checker.type_text(viewed);
                match length {
                    Some(length) => {
                        format!("slice `{written}` is outside `{name}`, whose length is {length}")
                    }
                    None => format!("slice `{written}` is outside every `{name}`"),
                }
            }
            Some([Some(first), Some(last)]) if first > last => {
                format!("slice `{written}` starts after it ends")
            }
            _ => return positions,
        };
        self.checker
            .error(diagnostics::INVALID_OPERATION, message, at);
        None
    }

    /// Look up an existing extent without evaluating the elements or any bounds.
    pub(crate) fn stored_length(&self, value: &thir::Expr) -> Option<u64> {
        let types = &self.checker.tables.types;
        let (_, length) = types[value.ty].elements()?;
        length.or_else(|| {
            let constant = self.body.constant_value(&value.kind, types)?;
            Some(constant.referenced_elements()?.len() as u64)
        })
    }
}

/// What to write instead of `.*` on the slice written `text`: a slice has
/// no bare element type for `.*` to give, so the help names what lends it
/// again.
pub(crate) fn lend_again_help(text: &str) -> String {
    format!("a slice is lent again as it is (`f({text})`), or as `&{text}[..]` / `&mut {text}[..]`")
}
