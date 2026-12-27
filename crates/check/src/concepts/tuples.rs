//! Tuples: the checker's file for `(A, B)`, the tuple literal `(a, b)`, a
//! part `t.0` and the pattern `(a, 1, ...)`, as the parser reads them. The
//! checker gives a `Type::Tuple`, laid out as a struct's record, so the
//! phases after it read a literal as an `ExprKind::RecordLiteral`, a part as
//! an `ExprKind::Field` and a pattern's part as an `ExprKind::Part`, and
//! know nothing of this file.

use crate::Checker;
use crate::builder;
use crate::destructure;
use arena::Id;
use arena::List;
use model::editor_facts;
use model::layout;
use model::semantic_types;
use model::thir;
use source::Span;
use tree::ast;

/// The tuple `(A, B, ...)` of `parts`, written at `span` as a type or as
/// a literal: invalid when a part is, or after an error there when it goes
/// over a limit (`Checker::within_limits`).
pub(crate) fn tuple_type(
    checker: &mut Checker<'_, '_>,
    parts: Box<[semantic_types::TypeId]>,
    span: Span,
) -> semantic_types::TypeId {
    if parts.contains(&semantic_types::TypeId::INVALID) {
        return semantic_types::TypeId::INVALID;
    }
    let tuple = (checker.tables.types).intern(semantic_types::Type::Tuple { parts });
    // An open one is laid out in each copy.
    let Some(&layout::Representation::Record { size, holders, .. }) =
        checker.tables.types.representation(tuple)
    else {
        return tuple;
    };
    checker.within_limits(tuple, size, holders, span)
}

/// `(a, b, ...)`, written at `span`: a tuple of the values. Given a tuple
/// type of as many parts, each value is checked as its part's type;
/// otherwise each part has its value's own type, as `let` would give it.
pub(crate) fn check_tuple_literal(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    parts: List<ast::Expr>,
    expected: Option<semantic_types::TypeId>,
    span: Span,
) -> thir::Expr {
    let given = match expected.map(|ty| &builder.checker.tables.types[ty]) {
        Some(semantic_types::Type::Tuple { parts: given }) if given.len() == parts.len() => {
            Some(given.clone())
        }
        _ => None,
    };
    let tree = &builder.checker.module().ast;
    let mut values = Vec::with_capacity(parts.len());
    let mut part_types = Vec::with_capacity(parts.len());
    for (place, part) in tree.children.lists.items(parts).enumerate() {
        let value = match &given {
            Some(given) => builder.add_required(part, given[place]),
            None => builder.add_expr(
                part,
                expected.filter(|&ty| ty == semantic_types::TypeId::INVALID),
            ),
        };
        if builder.reports_no_value(value, "hold") {
            part_types.push(semantic_types::TypeId::INVALID);
        } else {
            part_types.push(builder.body.exprs[value].ty);
        }
        let index = place as u32;
        let part_span = builder.body.exprs.span(value);
        let field = builder
            .body
            .add(thir::FieldValue { index, value }, part_span);
        values.push(field.into());
    }
    let ty = tuple_type(builder.checker, part_types.into(), span);
    thir::Expr {
        ty,
        kind: thir::ExprKind::RecordLiteral(builder.body.children.lists.add(&values)),
    }
}

/// `value.0`, the part of `place`, a tuple, at the place `field` writes as
/// a whole number.
pub(crate) fn check_tuple_part(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    place: Id<thir::Expr>,
    field: ast::Ident,
) -> thir::Expr {
    let ty = builder.body.exprs[place].ty;
    let semantic_types::Type::Tuple { parts } = &builder.checker.tables.types[ty] else {
        unreachable!("only a tuple's part is checked here")
    };
    let text = builder.checker.module().ast.file.slice(field.span);
    // Written as it is counted: `t.01` and `t.0x1` name no part.
    let index = (text.parse::<usize>().ok())
        .filter(|&index| index < parts.len() && index.to_string() == text);
    let Some(index) = index else {
        let last = parts.len() - 1;
        let message = format!("`{}` has no part `{text}`", builder.checker.type_text(ty));
        builder.checker.report(
            diagnostics::Diagnostic::new(diagnostics::UNKNOWN_FIELD, message)
                .label(builder.checker.current_declaration(), field.span, "")
                .help(format!("its parts are `.0` to `.{last}`"), Vec::new()),
        );
        return thir::Expr::INVALID;
    };
    let part_type = parts[index];
    let part = editor_facts::FactKind::Part {
        tuple: ty,
        place: index as u32,
    };
    (builder.checker).record(field.span, part);
    thir::Expr {
        ty: part_type,
        kind: thir::ExprKind::Field {
            value: place,
            index: index as u32,
        },
    }
}

/// Tuple parts after a `...` get their types from their final positions.
pub(crate) fn tuple_parts(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    value: Id<thir::Expr>,
    items: List<ast::Pattern>,
) -> Result<destructure::ShapeParts, diagnostics::Diagnostic> {
    let ty = builder.body.exprs[value].ty;
    let semantic_types::Type::Tuple { parts } = &builder.checker.tables.types[ty] else {
        let message = format!(
            "`( )` takes apart a tuple, found `{}`",
            builder.checker.type_text(ty)
        );
        return Err(diagnostics::Diagnostic::new(
            diagnostics::TYPE_MISMATCH,
            message,
        ));
    };
    destructure::placed_parts(
        builder.checker,
        builder.body,
        value,
        items,
        Some(parts.len() as u64),
        "part",
        |place| parts[place as usize],
    )
}
