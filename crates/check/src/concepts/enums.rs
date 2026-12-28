//! Enums: checking `enum { A, B: Payload }` declarations, case values
//! (`Enum::Case`, `Enum::Case::(payload)`, `Enum::Case::{ fields }`), `is`
//! tests and `match`. The checker gives a `Type::Enum`, an
//! `ExprKind::Variant`, an `ExprKind::IsCase` and an `ExprKind::Part`, and
//! a `match` becomes tests and blocks, so the phases after it know nothing
//! of `match`.

use crate::builder;
use arena::Id;
use arena::List;
use ids::DeclarationCopy;
use ids::DefId;
use model::layout;
use model::semantic_types;
use model::thir;
use source::Span;
use tree::ast;

use crate::Checker;
use crate::destructure;
use crate::pattern;

/// An enum type at `span` that no declaration names, which no check exists
/// for: an enum is declared.
pub(crate) fn resolve_enum_type(
    checker: &mut Checker<'_, '_>,
    span: Span,
) -> semantic_types::TypeId {
    checker.not_supported(span, "enum types")
}

/// The type the enum declaration `definition`, written `written` with
/// `variants`, declares, laid out for the target. Given an open type, as in
/// its own check, it stays a name: each copy is laid out.
pub(crate) fn declare_enum_type(
    checker: &mut Checker<'_, '_>,
    variants: List<ast::Variant>,
    definition: DefId,
    written: ast::TypeDecl,
) -> semantic_types::TypeId {
    let named = checker.declared_name(definition);
    let tree = &checker.module().ast;
    let mut payloads = Vec::with_capacity(variants.len());
    let mut invalid = false;
    for (index, variant) in tree.children.lists.items(variants).enumerate() {
        invalid |= !checker.declare_member(definition, index);
        let Some(payload) = tree.children.variants[variant].payload else {
            payloads.push(None);
            continue;
        };
        // As a struct's field: one that holds the enum, however deep, is a
        // cycle (`declare_struct_type`).
        let ty = checker.resolve_value_type(payload);
        invalid |= ty == semantic_types::TypeId::INVALID;
        payloads.push(Some(ty));
    }
    if invalid {
        return semantic_types::TypeId::INVALID;
    }
    if checker.tables.types.is_open(named) {
        checker.tables.keep_open_parts(payloads.into_iter());
        return named;
    }
    let representation = layout::variants(&checker.tables.types, &payloads);
    let layout::Representation::Variants { size, holders, .. } = representation else {
        unreachable!("`variants` makes variants")
    };
    let ty = checker.within_limits(named, size, holders, written.name.span);
    if ty != semantic_types::TypeId::INVALID {
        (checker.tables.types).define_enum(named, payloads.into(), representation);
    }
    ty
}

/// The payload type of each case of the enum type `ty`, in case order, asked
/// for at `span`; `None` for a type that is no enum.
fn payloads_of<'c>(
    checker: &'c mut Checker<'_, '_>,
    ty: semantic_types::TypeId,
    span: Span,
) -> Option<&'c [Option<semantic_types::TypeId>]> {
    match checker.tables.types[ty] {
        semantic_types::Type::Enum { .. } => {
            let types = &checker.tables.types;
            Some(types.declared_part_types(&types[ty]))
        }
        semantic_types::Type::Named {
            definition,
            arguments,
            ..
        } if model::program::entry(checker.modules, definition)
            .cases()
            .is_some() =>
        {
            let given = DeclarationCopy {
                definition,
                arguments,
            };
            checker.read_declaration(given);
            Some(checker.part_types_given(given, span))
        }
        _ => None,
    }
}

/// An enum case a path names: its enum's type, its place among the enum's
/// cases, its payload's type, if it has one, and where the path is written,
/// which messages quote.
#[derive(Clone, Copy)]
struct Case {
    enum_type: semantic_types::TypeId,
    place: u32,
    payload: Option<semantic_types::TypeId>,
    written: Span,
}

impl Case {
    /// The case as its path is written, which messages quote.
    fn text<'m>(&self, checker: &'m Checker<'_, '_>) -> &'m str {
        checker.module().ast.file.slice(self.written)
    }
}

/// The case the path `path` names; `None` after reporting one that names no
/// case, or when its enum has an error.
fn case_named(builder: &mut builder::ThirBuilder<'_, '_, '_>, path: Id<ast::Type>) -> Option<Case> {
    let resolved = builder.checker.resolve_value_path(path);
    case_resolved(builder, resolved, path)
}

/// The case `resolved`, what the path `path` names, is; `None` after
/// reporting one that names no case, or when its enum has an error.
fn case_resolved(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    resolved: Option<(thir::Symbol, Option<semantic_types::TypeId>)>,
    path: Id<ast::Type>,
) -> Option<Case> {
    let span = builder.checker.module().ast.types.span(path);
    let (symbol, owner) = resolved?;
    let thir::Symbol::Case { place, .. } = symbol else {
        let text = builder.checker.module().ast.file.slice(span);
        let message = format!("`{text}` is not an enum case");
        builder
            .checker
            .error(diagnostics::INVALID_OPERATION, message, span);
        return None;
    };
    let owner = owner.expect("a case is named through its enum");
    case_of(builder.checker, owner, place, span)
}

/// The case at `place` of the enum `owner`, named at `span`; `None` when the
/// enum has an error.
fn case_of(
    checker: &mut Checker<'_, '_>,
    owner: semantic_types::TypeId,
    place: u32,
    span: Span,
) -> Option<Case> {
    let enum_type = checker.value_type_at(owner, span);
    let payload = payloads_of(checker, enum_type, span)?[place as usize];
    // Payloads share their place, so the enum's layout does not show what
    // each one holds: a case named reads its payload's type.
    checker.read_types(payload);
    Some(Case {
        enum_type,
        place,
        payload,
        written: span,
    })
}

/// A value of the enum `case` belongs to, of that case, with `payload`.
fn variant(case: Case, payload: Option<Id<thir::Expr>>) -> thir::Expr {
    thir::Expr {
        ty: case.enum_type,
        kind: thir::ExprKind::Variant {
            case: case.place,
            payload,
        },
    }
}

/// `Enum::Case`, written at `span`: the case at `place` of the enum `owner`,
/// which has no payload.
pub(crate) fn check_case_value(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    owner: semantic_types::TypeId,
    place: u32,
    span: Span,
) -> thir::Expr {
    let Some(case) = case_of(builder.checker, owner, place, span) else {
        return thir::Expr::INVALID;
    };
    if case.payload.is_some() {
        let text = case.text(builder.checker);
        let message = format!("`{text}` takes a payload: write `{text}::(value)`");
        builder
            .checker
            .error(diagnostics::TYPE_MISMATCH, message, span);
        return thir::Expr::INVALID;
    }
    variant(case, None)
}

/// The case at `place` of `owner`, with a parenthesized or struct payload.
pub(crate) fn check_case_payload(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    owner: semantic_types::TypeId,
    place: u32,
    written: Span,
    payload: Id<ast::Expr>,
    span: Span,
) -> thir::Expr {
    let Some(case) = case_of(builder.checker, owner, place, written) else {
        builder.add_expr(payload, Some(semantic_types::TypeId::INVALID)); // for its own errors
        return thir::Expr::INVALID;
    };
    let Some(payload_type) = case.payload else {
        let text = case.text(builder.checker);
        let message = format!("`{text}` has no payload: write `{text}`");
        builder
            .checker
            .error(diagnostics::TYPE_MISMATCH, message, span);
        builder.add_expr(payload, Some(semantic_types::TypeId::INVALID));
        return thir::Expr::INVALID;
    };
    let payload = builder.add_required(payload, payload_type);
    variant(case, Some(payload))
}

/// Reports `case` unless it is a case of `enum_type`.
fn of_enum(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    case: Case,
    enum_type: semantic_types::TypeId,
) -> bool {
    if builder
        .checker
        .tables
        .types
        .could_be_same(case.enum_type, enum_type)
    {
        return true;
    }
    let message = format!(
        "`{}` is not a case of `{}`",
        case.text(builder.checker),
        builder.checker.type_text(enum_type)
    );
    builder
        .checker
        .error(diagnostics::TYPE_MISMATCH, message, case.written);
    false
}

/// `value is Enum::Case`: whether the enum value is of the case, without
/// moving it; through a reference to one, the value it refers to.
pub(crate) fn check_case_test(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    value: Id<ast::Expr>,
    case: Id<ast::Type>,
) -> thir::Expr {
    let checked = builder.add_expr(value, None);
    let named = case_named(builder, case);
    let ty = builder.body.exprs[checked].ty;
    let span = builder.body.exprs.span(checked);
    let (enum_type, through) = destructure::reached(&builder.checker.tables.types, ty);
    if enum_type == semantic_types::TypeId::INVALID {
        return thir::Expr::INVALID;
    }
    if !builder.checker.tables.types[enum_type].is_decided_per_copy()
        && payloads_of(builder.checker, enum_type, span).is_none()
    {
        let message = format!(
            "`is` takes an enum value, found `{}`",
            builder.checker.type_text(ty)
        );
        builder
            .checker
            .error(diagnostics::TYPE_MISMATCH, message, span);
        return thir::Expr::INVALID;
    }
    let Some(named) = named.filter(|&named| of_enum(builder, named, enum_type)) else {
        return thir::Expr::INVALID;
    };
    let place = if through.is_some() {
        let read = thir::Expr {
            ty: enum_type,
            kind: thir::ExprKind::Dereference(checked),
        };
        builder.body.add(read, span)
    } else {
        checked
    };
    thir::Expr {
        ty: semantic_types::TypeId::BOOL,
        kind: thir::ExprKind::IsCase {
            value: place,
            case: named.place,
        },
    }
}

/// `Enum::Case`, or `Enum::Case::(inner)`, written as `case` at `span`, of
/// the enum value `value`, a place: whether it is of the case, and, with
/// `inner`, the pattern `inner` of its payload (`pattern::check_pattern`).
pub(crate) fn check_case_pattern(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    value: Id<thir::Expr>,
    resolved: Option<(thir::Symbol, Option<semantic_types::TypeId>)>,
    case: Id<ast::Type>,
    inner: Option<Id<ast::Pattern>>,
    binds: destructure::Binds,
    span: Span,
) -> Option<pattern::CheckedPattern> {
    let tree = &builder.checker.module().ast;
    let enum_type = builder.body.exprs[value].ty;
    let named = case_resolved(builder, resolved, case);
    let Some(named) = named.filter(|&named| of_enum(builder, named, enum_type)) else {
        if let Some(inner) = inner {
            pattern::declare_unknown_arm_names(builder, inner, binds.visible_from);
        }
        return None;
    };
    // Either side can supply the known payload in `E<T>` against `E<i32>`.
    let types = &builder.checker.tables.types;
    let unknown = types[enum_type].is_decided_per_copy();
    let owner = if types.is_open(enum_type) {
        named.enum_type
    } else {
        enum_type
    };
    let payloads = payloads_of(builder.checker, owner, named.written)?;
    let cases = payloads.len();
    let inner = match (inner, payloads[named.place as usize]) {
        (None, _) => None,
        (Some(inner), Some(_)) if unknown => Some((inner, semantic_types::TypeId::UNDECIDED)),
        (Some(inner), Some(payload_type)) => Some((inner, payload_type)),
        (Some(inner), None) => {
            let text = named.text(builder.checker);
            let message = format!("`{text}` has no payload to match");
            let inner_span = tree.patterns.span(inner);
            builder
                .checker
                .error(diagnostics::TYPE_MISMATCH, message, inner_span);
            pattern::declare_unknown_arm_names(builder, inner, binds.visible_from);
            return None;
        }
    };
    pattern::check_case(builder, value, named.place, cases, inner, binds, span)
}

#[cfg(test)]
mod tests {
    //! Checking enums, their values, `is` and `match`.

    use crate::testing;

    /// The messages `text` gives, in order.
    fn messages(text: &str) -> Vec<String> {
        let (_, reported) = testing::bodies(text);
        reported
            .into_iter()
            .map(|(_, message, _)| message)
            .collect()
    }

    /// Values, tests and an exhaustive `match` are accepted.
    #[test]
    fn accepted() {
        let text = "enum Shape { Empty, Circle: f64, Square: f64 }
        fn Area(s: Shape) -> f64 {
            match s {
                Shape::Circle::(r) => { return r * r; }
                Shape::Square::(side) => { return side * side; }
                Shape::Empty => { return 0.0; }
            }
        }
        fn f() -> bool {
            let s = Shape::Circle::(2.0);
            return s is Shape::Empty;
        }";
        assert_eq!(messages(text), [] as [&str; 0]);
    }

    /// Each mistake is reported once, where it is written.
    #[test]
    fn errors() {
        let enum_text = "enum E { A, B: i32, A }\nfn f(e: E) { match e { E::A => {} } }";
        assert_eq!(
            messages(enum_text),
            ["`A` is already declared in this type"]
        );
        let text = "enum E { A, B: i32 }
        enum F { X }
        fn a() { E::B; }
        fn b() { E::A::(1); }
        fn c(e: E) { e is F::X; }
        fn d(e: E) { match e { E::A => { } } }
        fn g(e: E) { match e { E::A => { } _ => { } E::B => { } } }
        fn h(e: E) { match e { E::A => { } E::A => { } _ => { } } }
        fn i(n: i32) { n is E::A; }
        fn j(e: E) { match e { E::A => { } E::Bb => { } } }
        enum Out { One: E, Two }
        fn k(o: Out) { match o { Out::One::(E::A) => { } Out::Two => { } } }
        fn l() { let x = E::B::{ a = 1 }; let y = E::A::{ a = 1 }; }";
        assert_eq!(
            messages(text),
            [
                "`E::B` takes a payload: write `E::B::(value)`",
                "`E::A` has no payload: write `E::A`",
                "`F::X` is not a case of `E`",
                "`match` does not handle `E::B`",
                "unreachable pattern: earlier arms cover every value it matches",
                "unreachable pattern: earlier arms cover every value it matches",
                "`is` takes an enum value, found `i32`",
                "unknown name `Bb` in type `E`",
                "`match` does not handle all of `Out::One`",
                "`i32` is not a struct",
                "`E::A` has no payload: write `E::A`",
            ]
        );
    }
}
