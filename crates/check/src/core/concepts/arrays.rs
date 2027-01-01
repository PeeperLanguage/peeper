//! Array types, literals, indexing and length. Both written arrays and
//! arrays built for a call use the same length checks and THIR construction.

use std::num::NonZeroU32;

use crate::Checker;
use crate::core::builder;
use crate::core::destructure;
use crate::core::expression;
use crate::core::expression::entries::{EntryCount, EntryTarget};
use arena::{Id, List};
use diagnostics::suggest::nearest_name;
use model::semantic_types;
use model::semantic_types::{CheckedConstant, TypeId};
use model::thir;
use source::Span;
use tree::ast;
use tree::ast::Ident;

/// The type `[length]element`, written at `span`: the length is a whole
/// number without a suffix that an array can hold.
pub(crate) fn resolve_array_type(
    checker: &mut Checker<'_, '_>,
    length: Span,
    element: Id<ast::Type>,
    span: Span,
) -> semantic_types::TypeId {
    let literal = literal::numeric::split(checker.module().ast.file.slice(length));
    let value = literal.integer_value();
    if !literal.suffix.is_empty() || literal.is_float() {
        let message = "an array length is a whole number without a suffix";
        return checker.error(diagnostics::INVALID_TYPE, message, length);
    }
    if !checker.length_fits(&value, length) {
        return semantic_types::TypeId::INVALID;
    }
    let element = checker.resolve_value_type(element);
    checker.array_type(element, Some(value[0]), span)
}

/// An expected slice gives the element type alone. Without a hint, the
/// first entry supplies the type, so an empty literal needs a hint.
pub(crate) fn check_array_literal(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    entries: List<ast::Expr>,
    expected: Option<TypeId>,
    span: Span,
) -> thir::Expr {
    let types = &builder.checker.tables.types;
    let given = expected
        .map(|ty| types.real(ty))
        .and_then(|ty| Some((ty, types[ty].elements()?)));
    let element = given
        .map(|(_, (element, _))| element)
        .or_else(|| builder.unknown_part(expected));
    let length = given.and_then(|(ty, (_, length))| Some((ty, length?)));
    let entries = builder.checker.module().ast.children.lists.items(entries);
    builder
        .check_entries(
            entries.map(|id| (id, None)),
            EntryTarget::Array { element, length },
            span,
        )
        .0
}

impl builder::ThirBuilder<'_, '_, '_> {
    pub(crate) fn finish_array_literal(
        &mut self,
        parts: &[NonZeroU32],
        element: Option<TypeId>,
        length: Option<(TypeId, u64)>,
        count: Option<EntryCount>,
        span: Span,
    ) -> thir::Expr {
        let Some(element) = element else {
            let message = "`[]` has no values to give its type: write the type it is \
                           given, as `let values: [0]i32 = [];`";
            self.checker.error(diagnostics::MISSING_TYPE, message, span);
            return thir::Expr::INVALID;
        };
        if length.is_none()
            && element != TypeId::INVALID
            && let Some((spread, reason)) = count.and_then(|count| count.later)
        {
            let message = format!("{reason}; give the array a type with its length");
            self.checker
                .error(diagnostics::TYPE_MISMATCH, message, spread);
        } else if let Some(array) = self.array_from_entries(parts, element, length, count, span) {
            return array;
        }
        // A failed literal still supplies the types of a.len and a[i].
        let ty = match length {
            Some((ty, _)) => ty,
            None => self.checker.array_type(element, None, span),
        };
        self.body.failed_expr(ty, parts)
    }

    /// A declared length can be checked at runtime. Inference needs a
    /// count now, or in each concrete copy of a generic function.
    pub(crate) fn array_from_entries(
        &mut self,
        parts: &[NonZeroU32],
        element: TypeId,
        length: Option<(TypeId, u64)>,
        count: Option<EntryCount>,
        span: Span,
    ) -> Option<thir::Expr> {
        let EntryCount {
            known,
            later,
            per_copy,
        } = count.filter(|_| element != TypeId::INVALID)?;
        let ty = match length {
            None if per_copy => self.checker.array_type(element, None, span),
            None => {
                if !self
                    .checker
                    .length_fits(&[known as u64, (known >> 64) as u64], span)
                {
                    return None;
                }
                self.checker.array_type(element, Some(known as u64), span)
            }
            Some((ty, length)) => {
                let length = u128::from(length);
                let more = later.is_some() || per_copy;
                if known > length || (!more && known < length) {
                    let found = if more { "at least " } else { "" };
                    let message = format!(
                        "`{}` needs {length} values, found {found}{known}",
                        self.checker.type_text(ty)
                    );
                    self.checker
                        .error(diagnostics::TYPE_MISMATCH, message, span);
                    return None;
                }
                ty
            }
        };
        Some(thir::Expr {
            ty,
            kind: thir::ExprKind::ArrayLiteral(self.body.children.lists.add(parts)),
        })
    }
}

pub(in crate::core) fn check_length(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    viewed: TypeId,
    field: Ident,
) -> bool {
    // shortcut: `len` as a field until the language can write it as a free
    // function over any array; then move it there.
    let text = field.text(&builder.checker.module().ast.file);
    if text != resolve::LENGTH {
        let viewed = builder.checker.type_text(viewed);
        let message = format!("`{viewed}` has no field `{text}`");
        let meant = nearest_name(text, [(resolve::LENGTH, 0)]).map(str::to_string);
        builder
            .checker
            .report_unknown(diagnostics::UNKNOWN_FIELD, field.span, message, meant);
        return false;
    }
    true
}

pub(in crate::core) fn folded_length(
    builder: &builder::ThirBuilder<'_, '_, '_>,
    value: Id<thir::Expr>,
    viewed: TypeId,
) -> Option<thir::Expr> {
    let length = builder.foldable_array_length(value, viewed)?;
    Some(expression::constant_expr(Some(length.clone())))
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// A fixed length needs no pointer read unless a call or a dynamic index must run.
    #[inline]
    pub(in crate::core) fn foldable_array_length(
        &self,
        mut value: Id<thir::Expr>,
        viewed: TypeId,
    ) -> Option<&CheckedConstant> {
        let types = &self.checker.tables.types;
        let semantic_types::Type::Array { length, .. } = &types[viewed] else {
            return None;
        };
        let exprs = &self.body.exprs;
        loop {
            value = match exprs[value].kind {
                thir::ExprKind::Variable(_) | thir::ExprKind::Constant(_) => return Some(length),
                thir::ExprKind::Field { value, .. } | thir::ExprKind::Dereference(value) => value,
                thir::ExprKind::Index { array, index, .. }
                    if matches!(exprs[index].kind, thir::ExprKind::Constant(_))
                        && !types[exprs[array].ty].is_slice_shaped() =>
                {
                    array
                }
                _ => return None,
            };
        }
    }
}

pub(in crate::core) fn read_length(
    builder: &builder::ThirBuilder<'_, '_, '_>,
    value: Id<thir::Expr>,
) -> thir::Expr {
    thir::Expr {
        ty: builder.checker.tables.types.usize,
        kind: thir::ExprKind::Length(value),
    }
}

impl builder::ThirBuilder<'_, '_, '_> {
    /// A written range needs a borrow. Ordinary indexes can follow a reference or raw pointer.
    pub(in crate::core) fn check_index(
        &mut self,
        source: Id<ast::Expr>,
        subscript: Id<ast::Expr>,
        span: Span,
    ) -> thir::Expr {
        let tree = &self.checker.module().ast;
        if tree.written_range(subscript).is_some() {
            let message = format!("slicing borrows; write `&{}`", tree.file.slice(span));
            self.checker
                .error(diagnostics::INVALID_OPERATION, message, span);
            return thir::Expr::INVALID;
        }
        let value = self.add_expr(source, None);
        let array = self.through_pointer(value, self.body.exprs.span(value));
        let at = self.add_expr(subscript, Some(self.checker.tables.types.usize));
        index(self, array, at)
    }
}

/// Both `x[i]` and `&x[i..]` still check their bounds when x has type T.
pub(super) fn indexed_elements(ty: &semantic_types::Type) -> Option<(TypeId, Option<u64>)> {
    if ty.is_decided_per_copy() {
        Some((TypeId::UNDECIDED, None))
    } else {
        ty.elements()
    }
}

/// Source indexes and generated loop accesses follow the same rules.
pub(crate) fn index(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    array: Id<thir::Expr>,
    index: Id<thir::Expr>,
) -> thir::Expr {
    let operands = [array.into(), index.into()];
    let ty = builder.body.exprs[array].ty;
    let Some(elements) = indexed_elements(&builder.checker.tables.types[ty]) else {
        if ty != TypeId::INVALID {
            let message = format!("`{}` cannot be indexed", builder.checker.type_text(ty));
            let span = builder.body.exprs.span(array);
            builder
                .checker
                .error(diagnostics::INVALID_OPERATION, message, span);
        }
        return builder.body.failed_expr(TypeId::INVALID, &operands);
    };
    let (element, length) = elements;
    if let semantic_types::Type::Range { .. } =
        builder.checker.tables.types[builder.body.exprs[index].ty]
    {
        let span = builder.body.exprs.span(index);
        builder
            .checker
            .not_supported(span, "range values as indexes");
        return builder.body.failed_expr(element, &operands);
    }
    if builder.require_integer(index, "an index").is_none() {
        return builder.body.failed_expr(element, &operands);
    }
    if let Some(access) = builder
        .body
        .index(&builder.checker.tables.types, array, index, elements)
    {
        if !access.is_invalid() {
            builder.make_place(array);
        }
        return access;
    }
    let span = builder.body.exprs.span(index);
    let written = builder.checker.module().ast.file.slice(span);
    let viewed = builder.checker.type_text(ty);
    let message = match length {
        Some(length) => {
            format!("index `{written}` is outside `{viewed}`, whose length is {length}")
        }
        None => format!("index `{written}` is outside every `{viewed}`"),
    };
    builder
        .checker
        .error(diagnostics::INVALID_OPERATION, message, span);
    builder.body.failed_expr(element, &operands)
}

/// Every position in an array has the same element type, even before
/// a generic spread gives the array its length.
pub(crate) fn array_parts(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    value: Id<thir::Expr>,
    items: List<ast::Pattern>,
) -> Result<destructure::ShapeParts, diagnostics::Diagnostic> {
    let ty = builder.body.exprs[value].ty;
    let array = &builder.checker.tables.types[ty];
    let semantic_types::Type::Array { element, length } = array else {
        let message = format!(
            "`[ ]` takes apart an array, found `{}`",
            builder.checker.type_text(ty)
        );
        return Err(diagnostics::Diagnostic::new(
            diagnostics::TYPE_MISMATCH,
            message,
        ));
    };
    let (element, length) = (*element, length.known_length());
    destructure::placed_parts(
        builder.checker,
        builder.body,
        value,
        items,
        length,
        "element",
        |_| element,
    )
}

#[cfg(test)]
mod tests {
    //! Checking arrays: the literals' lengths and entries, temporaries, and
    //! `const` values whose type names a type parameter.

    use crate::core::testing;

    /// A literal takes its element type and length from the array type it is
    /// given; without one, its first entry's type, and the number of values
    /// its entries give, a spread's too.
    #[test]
    fn literals() {
        let (bodies, reported) = testing::bodies(
            "fn f(a: [2]i32) {
                let b = [1, a..., 4];
                let c: [3]i32 = [1, 2];
                let d: [2]u8 = [1, 2];
                let e = [1u8, 2];
            }",
        );
        assert_eq!(
            reported,
            [(
                "T0001",
                "`[3]i32` needs 3 values, found 2".to_string(),
                "[1, 2]".to_string()
            )]
        );
        assert_eq!(
            bodies,
            [
                "    let b.1 = [4]i32{ 1:i32, (a.0)..., 4:i32 }\n    let c.2 = invalid\n    \
              let d.3 = [2]u8{ 1:u8, 2:u8 }\n    let e.4 = [2]u8{ 1:u8, 2:u8 }\n"
            ]
        );
    }

    #[test]
    fn slice_bounds_supply_a_count_without_reading_the_elements() {
        let (_, errors) = testing::bodies(
            "fn f(xs: &[]i32) {
                let a = [&xs[1..=2]...];
                let two: [2]i32 = a;
                let b = [xs...];
            }",
        );
        assert_eq!(
            errors,
            testing::reported(&[(
                "T0001",
                "a slice's type does not specify its length; give the array a type with its length",
                "xs..."
            )])
        );
    }

    #[test]
    fn inferred_length_reports_only_the_jump_in_the_calculation() {
        let (_, errors) = testing::bodies(
            "fn f(flag: ?bool, end: ?i32) {
                const K = {
                    for {
                        let a = [(0..{
                            let skip = false && (flag orelse continue);
                            end orelse break
                        })...];
                        break;
                    }
                    1
                };
            }",
        );
        assert_eq!(
            errors,
            testing::reported(&[("P0004", "`break` never produces a value", "break")])
        );
    }

    /// A temporary is stored where it is computed, and each one a `let`'s
    /// value makes is marked to last with it; one in a plain statement is not.
    /// An array's temporary is indexed and looped over as a variable is.
    #[test]
    fn temporaries() {
        let (bodies, reported) = testing::bodies(
            "fn make() -> [2]i32 { return [1, 2]; }
            fn id(r: &mut i32) -> &mut i32 in r { return r; }
            fn sum(values: &[]i32) -> i32 { return values[0]; }
            fn f() {
                let total = sum(&make());
                let kept = &make();
                let first = make()[0];
                let mut x = 1;
                id(&mut x).* = 2;
                for v in &make() { }
            }",
        );
        assert!(reported.is_empty(), "{reported:?}");
        assert_eq!(
            bodies[3],
            "    let total.1 = call f2(&(kept _.0 = call f0():[2]i32)):i32
    let kept.3 = &(kept _.2 = call f0():[2]i32)
    let first.5 = (kept _.4 = call f0():[2]i32)[at 0:u64]
    let mut x.6 = 1:i32
    (_.7 = call f1(&mut x.6):&mut i32).* = 2:i32
    {
        let _.9 = &(kept _.8 = call f0():[2]i32)
        for _.10 in 0:u64..2:u64 by 1:u64 {
            let v.11 = &_.9.*[at _.10]
        }
    }
"
        );
    }

    /// The angle list declares T even if the call supplies it after the array.
    #[test]
    fn const_array_of_a_type_parameter() {
        let check = |text| {
            let ((), reported) = testing::with_functions(text, |checker, functions| {
                let (definition, name) = functions[0];
                checker.declared_type(definition, name);
            });
            reported
        };
        assert_eq!(check("fn Typed<T>(T: type, const a: [2]T) {}"), []);
        assert_eq!(check("fn Typed<T>(const a: [2]T, T: type) {}"), []);
    }
}
