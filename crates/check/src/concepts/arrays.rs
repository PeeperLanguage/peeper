//! Array types, literals, indexing and length. Both written arrays and
//! arrays built for a call use the same length checks and THIR construction.

use std::num::NonZeroU32;

use crate::Checker;
use crate::builder;
use crate::destructure;
use crate::expression::entries::EntryCount;
use crate::expression::places::Projection;
use arena::Id;
use arena::List;
use diagnostics::suggest::nearest_name;
use mir::constant;
use model::semantic_types;
use model::semantic_types::CheckedConstant;
use model::semantic_types::TypeId;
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
    let length = checker.tables.types.array_length(value[0]);
    checker.array_type(element, length, span)
}

/// Only the projections evaluated by this range can prevent its count.
pub(crate) struct PendingRange {
    pub(crate) spread: Id<thir::Expr>,
    pub(crate) entry: Span,
    pub(crate) nested: Vec<Projection>,
}

/// The elements have been checked, but some counts depend on whether
/// the enclosing expression has to run at compile time.
pub(crate) struct PendingArray {
    pub(crate) element: TypeId,
    parts: Vec<NonZeroU32>,
    ranges: Vec<PendingRange>,
    count: Option<EntryCount>,
}

impl PendingArray {
    pub(crate) fn finish(
        self,
        builder: &mut builder::ThirBuilder<'_, '_, '_>,
        span: Span,
    ) -> thir::Expr {
        let demand = matches!(builder.evaluation, builder::Evaluation::Constant);
        let mut count = self.count;
        for range in self.ranges {
            if !builder.finish_projections(range.nested) {
                count = None;
                continue;
            }
            // A bad earlier element can leave the array type unknown. Use this spread's own type.
            let added = builder.count_spread(range.spread, &mut None, range.entry, demand);
            count = count.zip(added).map(|(total, added)| total.plus(added));
        }
        builder
            .array_from_entries(&self.parts, self.element, None, count, span)
            .unwrap_or_else(|| builder.failed_expr(TypeId::INVALID, &self.parts))
    }
}

/// An expected slice gives the element type alone. Without a hint, the
/// first entry supplies the type, so an empty literal needs a hint.
pub(crate) fn check_array_literal(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    entries: List<ast::Expr>,
    expected: Option<TypeId>,
    span: Span,
    pending: Option<&mut Option<PendingArray>>,
) -> thir::Expr {
    let types = &builder.checker.tables.types;
    let given = expected
        .map(|ty| types.real(ty))
        .and_then(|ty| Some((ty, types[ty].elements()?)));
    let element = given
        .map(|(_, (element, _))| element)
        .or_else(|| expected.filter(|&ty| ty == TypeId::INVALID));
    let length = given.and_then(|(ty, (_, length))| Some((ty, length?)));
    let entries = builder.checker.module().ast.children.lists.items(entries);
    let mut ranges = Vec::new();
    let (parts, count, element) = builder.check_entries(
        entries.map(|id| (id, None)),
        element,
        length.map(|(ty, _)| ty),
        length.is_none(),
        pending.as_ref().map(|_| &mut ranges),
    );
    let Some(element) = element else {
        let message = "`[]` has no values to give its type: write the type it is \
                       given, as `let values: [0]i32 = [];`";
        builder
            .checker
            .error(diagnostics::MISSING_TYPE, message, span);
        return thir::Expr::INVALID;
    };
    if let Some(pending) = pending
        && !ranges.is_empty()
    {
        *pending = Some(PendingArray {
            element,
            parts,
            ranges,
            count,
        });
        return thir::Expr::UNDECIDED;
    }
    builder
        .array_from_entries(&parts, element, length, count, span)
        .unwrap_or_else(|| builder.failed_expr(TypeId::INVALID, &parts))
}

impl builder::ThirBuilder<'_, '_, '_> {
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
        let ty = match (length, later) {
            (None, Some((spread, reason))) => {
                let message = format!("{reason}; give the array a type with its length");
                self.checker
                    .error(diagnostics::TYPE_MISMATCH, message, spread);
                return None;
            }
            (None, None) if per_copy => {
                let length = CheckedConstant::PerCopy(self.checker.tables.types.usize);
                self.checker.array_type(element, length, span)
            }
            (None, None) => {
                if !self
                    .checker
                    .length_fits(&[known as u64, (known >> 64) as u64], span)
                {
                    return None;
                }
                let length = self.checker.tables.types.array_length(known as u64);
                self.checker.array_type(element, length, span)
            }
            (Some((ty, length)), later) => {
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

/// `value.len`, written `value.field`, where `viewed` is the type of `value`
/// or of what it points to: an array's, a slice's or a `&str`'s length, its
/// only field. An array's type gives it, so the array is not read where
/// computing it runs nothing.
pub(crate) fn check_length(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    value: Id<thir::Expr>,
    viewed: semantic_types::TypeId,
    field: Ident,
) -> thir::Expr {
    // shortcut: `len` as a field until the language can write it as a free
    // function over any array; then move it there.
    let text = field.text(&builder.checker.module().ast.file);
    if text != "len" {
        let viewed = builder.checker.type_text(viewed);
        let message = format!("`{viewed}` has no field `{text}`");
        let meant = nearest_name(text, [("len", 0)]).map(str::to_string);
        builder
            .checker
            .report_unknown(diagnostics::UNKNOWN_FIELD, field.span, message, meant);
        return thir::Expr::INVALID;
    }
    // An array's length is folded only where computing the array runs
    // nothing: a variable or constant, its fields and dereferences, and
    // elements at constant indexes, which are checked here. A call, a
    // run-time index or a literal's parts still run, and may fail.
    let mut part = value;
    let runs_nothing = loop {
        match builder.body.exprs[part].kind {
            thir::ExprKind::Variable(_) | thir::ExprKind::Constant(_) => break true,
            thir::ExprKind::Field { value, .. } | thir::ExprKind::Dereference(value) => {
                part = value;
            }
            thir::ExprKind::Index { array, index }
                if matches!(builder.body.exprs[index].kind, thir::ExprKind::Constant(_))
                    && !builder.checker.tables.types[builder.body.exprs[array].ty]
                        .is_slice_shaped() =>
            {
                part = array;
            }
            _ => break false,
        }
    };
    // An array's type gives its length. A slice or `&str` carries the
    // length in the value, read through any reference to it.
    if runs_nothing
        && let semantic_types::Type::Array { length, .. } = &builder.checker.tables.types[viewed]
    {
        return crate::expression::constant_expr(Some(length.clone()));
    }
    let value = builder.through_pointer(value, builder.body.exprs.span(value));
    thir::Expr {
        ty: builder.checker.tables.types.usize,
        kind: thir::ExprKind::Length(value),
    }
}

/// Check constant indexes against the known length. A slice's upper
/// bound is checked at runtime, but a negative index is always invalid.
pub(crate) fn valid_index(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    ty: semantic_types::TypeId,
    index: Id<thir::Expr>,
    length: Option<u64>,
) -> bool {
    if let semantic_types::Type::Range { .. } =
        builder.checker.tables.types[builder.body.exprs[index].ty]
    {
        let span = builder.body.exprs.span(index);
        builder
            .checker
            .not_supported(span, "range values as indexes");
        return false;
    }
    let Some(integer) = builder.integer_index(index) else {
        return false;
    };
    let thir::ExprKind::Constant(constant::Value::Integer(value)) = &builder.body.exprs[index].kind
    else {
        return true;
    };
    let position = bigint::to_u64(integer.bits, integer.signed, value);
    if position.is_some_and(|at| length.is_none_or(|length| at < length)) {
        return true;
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
    false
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
    let semantic_types::Type::Array { element, .. } = *array else {
        let message = format!(
            "`[ ]` takes apart an array, found `{}`",
            builder.checker.type_text(ty)
        );
        return Err(diagnostics::Diagnostic::new(
            diagnostics::TYPE_MISMATCH,
            message,
        ));
    };
    let length = array.elements().and_then(|(_, length)| length);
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

    use crate::testing;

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
