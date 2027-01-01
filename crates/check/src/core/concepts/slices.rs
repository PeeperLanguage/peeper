//! `&array[start..end]` and `&mut array[start..end]` borrow elements
//! of an array or another slice.

use crate::core::builder;
use crate::core::concepts::arrays;
use arena::Id;
use model::semantic_types::{Type, TypeId};
use model::thir;
use source::Span;
use tree::ast;

impl builder::ThirBuilder<'_, '_, '_> {
    /// In `&mut r[i..j]`, `indexed` spans `r[i..j]` and `range` names `i..j`.
    pub(in crate::core) fn check_slice(
        &mut self,
        mutable: bool,
        source: Id<ast::Expr>,
        range: Id<ast::Expr>,
        written: ast::WrittenRange,
        indexed: Span,
    ) -> thir::Expr {
        if let Some(step) = written.step {
            let step_span = self.checker.module().ast.exprs.span(step);
            self.checker.error(
                diagnostics::INVALID_OPERATION,
                "a slice has no step",
                step_span,
            );
            return thir::Expr::INVALID;
        }
        let value = self.add_expr(source, None);
        let array_span = self.body.exprs.span(value);
        // shortcut: a slice through a raw pointer holds no loan; allow it,
        // as `&p.*` is, when a program needs it.
        if let Type::RawPointer { .. } = self.checker.tables.types[self.body.exprs[value].ty] {
            self.checker
                .not_supported(array_span, "slices taken through raw pointers");
            return thir::Expr::INVALID;
        }
        let array = self.through_pointer(value, indexed);
        let viewed = self.body.exprs[array].ty;
        let Some((element, length)) = arrays::indexed_elements(&self.checker.tables.types[viewed])
        else {
            if viewed != TypeId::INVALID {
                let message = format!("`{}` cannot be sliced", self.checker.type_text(viewed));
                self.checker
                    .error(diagnostics::INVALID_OPERATION, message, array_span);
            }
            return thir::Expr::INVALID;
        };
        let Some([start, end]) = check_slice_ends(self, written, viewed, length, range) else {
            return thir::Expr::INVALID;
        };
        let slice = (self.checker.tables.types).intern(Type::Slice { mutable, element });
        // A mutable slice can lend its elements even through an immutable binding.
        if !self.checker.tables.types[viewed].is_decided_per_copy() {
            self.check_lending(slice, array);
        }
        thir::Expr {
            ty: slice,
            kind: thir::ExprKind::Slice {
                array,
                start,
                end,
                inclusive: written.inclusive,
            },
        }
    }
}

/// Written bounds share an integer type, defaulting to `usize`. Known bounds
/// must fit the array or a slice's `usize` and be in order when both are known.
fn check_slice_ends(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    written: ast::WrittenRange,
    viewed: TypeId,
    length: Option<u64>,
    range: Id<ast::Expr>,
) -> Option<[Option<Id<thir::Expr>>; 2]> {
    let usize = Some(builder.checker.tables.types.usize);
    let ends = match [written.start, written.end] {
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
    builder.checked_slice_positions(viewed, length, ends, written.inclusive, at)?;
    Some(ends)
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// An inferred length can make a computed bound known after the initial check.
    pub(crate) fn checked_slice_positions(
        &mut self,
        viewed: TypeId,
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

    /// A slice already borrows its elements. It has no bare value for `.*` to give.
    pub(in crate::core) fn lend_again_help(&self, value: Id<thir::Expr>) -> Option<String> {
        let ty = self.body.exprs[value].ty;
        if !matches!(self.checker.tables.types[ty], Type::Slice { .. }) {
            return None;
        }
        let text = self
            .checker
            .module()
            .ast
            .file
            .slice(self.body.exprs.span(value));
        Some(format!(
            "a slice is lent again as it is (`f({text})`), or as `&{text}[..]` / `&mut {text}[..]`"
        ))
    }
}
