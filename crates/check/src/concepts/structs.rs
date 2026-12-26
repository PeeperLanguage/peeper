//! Structs: checking `struct { name: Type, ... }` declarations,
//! `Type::{ name = value, ... }` literals, `.{ name, ... }` patterns, and
//! reading a field, as in `point.x`. The checker gives a `Type::Struct`, an
//! `ExprKind::RecordLiteral`, an `ExprKind::Field` and, for a pattern, an
//! `ExprKind::Part` for each field, so the phases after it know nothing of
//! this file. Which values have fields, the dispatch decides
//! (`expression/places.rs`).

use crate::builder;
use arena::Id;
use arena::List;
use diagnostics::Diagnostic;
use diagnostics::suggest::nearest_name;
use ids::DeclarationCopy;
use ids::DefId;
use model::editor_facts;

use model::layout;
use model::semantic_types;
use model::thir;
use rustc_hash::FxHashSet;
use source::Span;
use std::cell::LazyCell;
use std::num;
use tree::ast;
use tree::ast::Ident;

use crate::Checker;
use crate::destructure;
use crate::destructure::ShapeParts;

/// The type a struct type written at `span` names: none yet, as only a
/// declared struct is checked.
pub(crate) fn resolve_struct_type(
    checker: &mut Checker<'_, '_>,
    span: Span,
) -> semantic_types::TypeId {
    checker.not_supported(span, "struct types")
}

/// The type the struct declaration `definition`, written `written` with
/// `fields`, declares, its fields laid out for the target. Given an open
/// type, as in its own check, it stays a name: each copy is laid out.
pub(crate) fn declare_struct_type(
    checker: &mut Checker<'_, '_>,
    fields: List<ast::Field>,
    definition: DefId,
    written: ast::TypeDecl,
) -> semantic_types::TypeId {
    let named = checker.declared_name(definition);
    let tree = &checker.module().ast;
    let mut field_types = Vec::with_capacity(fields.len());
    let mut invalid = false;
    for (index, field) in tree.children.lists.items(fields).enumerate() {
        invalid |= !checker.declare_member(definition, index);
        let ty = tree.children.fields[field].ty;
        // A struct held by value is checked here: one that holds
        // itself, however deep, is a cycle, as is one a reference
        // field reaches: a reference's target is a complete type.
        // A raw pointer's need not be (`resolve_type`).
        field_types.push(checker.resolve_value_type(ty));
    }
    // Invalid when a field is, as an array is when its element
    // is, so no later phase lays out a field it cannot.
    if invalid || field_types.contains(&semantic_types::TypeId::INVALID) {
        return semantic_types::TypeId::INVALID;
    }
    if checker.tables.types.is_open(named) {
        checker
            .tables
            .keep_open_parts(field_types.into_iter().map(Some));
        return named;
    }
    let record = layout::record(&checker.tables.types, &field_types);
    let layout::Representation::Record { size, holders, .. } = record else {
        unreachable!("`record` makes a record")
    };
    let ty = checker.within_limits(named, size, holders, written.name.span);
    if ty != semantic_types::TypeId::INVALID {
        checker
            .tables
            .types
            .define_struct(named, &field_types, record);
    }
    ty
}

/// `.{ name = value, ... }`, written at `span`, of the struct type
/// `expected`: a struct value with each field set once. A field that is
/// unknown, set twice or missing is reported.
pub(crate) fn check_struct_literal(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    fields: List<ast::FieldValue>,
    span: Span,
    expected: Option<semantic_types::TypeId>,
) -> thir::Expr {
    let tree = &builder.checker.module().ast;
    let ty = expected.unwrap_or_else(|| {
        let message = "this struct literal needs its type: write `Type::{` in place of `.{`";
        builder
            .checker
            .error(diagnostics::MISSING_TYPE, message, span)
    });
    let Some(definition) = struct_definition(builder, ty, span) else {
        let open = builder.checker.tables.types[ty].is_decided_per_copy();
        // For their own errors; what each field's type is, is not known.
        for field in tree.children.lists.items(fields) {
            let value = tree.children.field_values[field].value;
            builder.add_expr(value, Some(semantic_types::TypeId::INVALID));
        }
        if open {
            return thir::Expr::UNDECIDED;
        }
        return thir::Expr::INVALID;
    };
    // Where each field is set, by its index.
    let count = model::program::field_names(builder.checker.modules, definition).count();
    let mut set: Vec<Option<Span>> = vec![None; count];
    let mut checked: Vec<num::NonZeroU32> = Vec::with_capacity(fields.len());
    let written = LazyCell::new(|| {
        tree.children
            .lists
            .items(fields)
            .map(|id| tree.children.field_values[id].name.text(&tree.file))
            .collect::<FxHashSet<_>>()
    });
    for field in tree.children.lists.items(fields) {
        let ast::FieldValue { name, value } = tree.children.field_values[field];
        (builder.checker).record_queried(name.span, editor_facts::FactKind::MemberOf(ty));
        let Some((index, field_type)) =
            field_index(builder, ty, name, None, |n| written.contains(n))
        else {
            builder.add_expr(value, Some(semantic_types::TypeId::INVALID)); // for its own errors
            continue;
        };
        if let Some(first) = set[index] {
            report_named_twice(builder, name, first, "set");
            builder.add_expr(value, None);
            continue;
        }
        set[index] = Some(name.span);
        let value = builder.add_required(value, field_type);
        let index = index as u32;
        checked.push(
            builder
                .body
                .add(thir::FieldValue { index, value }, name.span)
                .into(),
        );
    }
    if let Some(message) = missing_fields(builder, definition, ty, &set) {
        builder
            .checker
            .error(diagnostics::MISSING_FIELD, message, span);
    }

    thir::Expr {
        ty,
        kind: thir::ExprKind::RecordLiteral(builder.body.children.lists.add(&checked)),
    }
}

/// `.{ name, name as pattern, ... }`, the struct pattern `pattern`,
/// taking apart `value`, a place of a struct: each field it names, read
/// from `value`, with the pattern written after `as`, or the field itself,
/// which gives its own name.
pub(crate) fn struct_parts(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    value: Id<thir::Expr>,
    pattern: Id<ast::Pattern>,
) -> ShapeParts {
    let tree = &builder.checker.module().ast;
    let span = tree.patterns.span(pattern);
    let ast::Pattern::Struct(items) = tree.patterns[pattern] else {
        unreachable!("only a struct pattern is taken apart here")
    };
    let ty = builder.body.exprs[value].ty;
    let Some(definition) = struct_definition(builder, ty, span) else {
        return ShapeParts::unplaced(pattern);
    };
    destructure::record_matched(builder, span, value);
    // Where each field is named, by its index.
    let count = model::program::field_names(builder.checker.modules, definition).count();
    let mut named: Vec<Option<Span>> = vec![None; count];
    let mut rest = false;
    let mut shape = ShapeParts {
        parts: Vec::with_capacity(items.len()),
        complete: true,
    };
    let written = LazyCell::new(|| {
        tree.children
            .lists
            .items(items)
            .filter_map(|id| match tree.patterns[id] {
                ast::Pattern::Field { field, .. } => Some(field.text(&tree.file)),
                _ => None,
            })
            .collect::<FxHashSet<_>>()
    });
    for item in tree.children.lists.items(items) {
        let (field, inner) = match tree.patterns[item] {
            ast::Pattern::Field { field, pattern } => (field, pattern),
            ast::Pattern::Rest => {
                rest = true;
                continue;
            }
            // The parser reported it.
            _ => {
                shape.complete = false;
                continue;
            }
        };
        (builder.checker).record_queried(field.span, editor_facts::FactKind::MemberOf(ty));
        let target = inner.unwrap_or(item);
        let found = field_index(builder, ty, field, Some(target), |n| written.contains(n));
        let part = found.and_then(|(index, field_type)| {
            if let Some(first) = named[index] {
                report_named_twice(builder, field, first, "named");
                return None;
            }
            named[index] = Some(field.span);
            Some(destructure::read_part(
                builder.body,
                value,
                index as u64,
                field_type,
                field.span,
            ))
        });
        shape.complete &= part.is_some();
        shape.parts.push((part, target));
    }
    if !rest && let Some(message) = missing_fields(builder, definition, ty, &named) {
        builder.checker.report(
            Diagnostic::new(diagnostics::MISSING_FIELD, message)
                .label(builder.checker.current_declaration(), span, "")
                .help("name each, or add `...` for the rest", Vec::new()),
        );
        shape.complete = false;
    }
    shape
}

/// The declaration of `ty`, the struct type a literal or a pattern written
/// at `span` lists the fields of, read by the result being built, as its
/// type may be given, not written (`.{`). `None` for a type with no fields:
/// reported, unless it was reported where it was written, or each copy
/// decides it, as `T` in a generic function, whose own check reads no
/// fields.
fn struct_definition(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    ty: semantic_types::TypeId,
    span: Span,
) -> Option<DefId> {
    let types = &builder.checker.tables.types;
    if has_fields(builder.checker, ty) {
        let definition = types[ty]
            .definition()
            .expect("a type with fields is declared");
        let arguments = types[ty].arguments();
        builder.checker.read_declaration(DeclarationCopy {
            definition,
            arguments,
        });
        return Some(definition);
    }
    if ty != semantic_types::TypeId::INVALID && !types[ty].is_decided_per_copy() {
        let message = format!("`{}` is not a struct", builder.checker.type_text(ty));
        builder
            .checker
            .error(diagnostics::TYPE_MISMATCH, message, span);
    }
    None
}

/// Reports `field`, already `done` at `first` in the same literal or
/// pattern: "set" or "named".
fn report_named_twice(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    field: Ident,
    first: Span,
    done: &str,
) {
    let text = field.text(&builder.checker.module().ast.file);
    let owner = builder.checker.current_declaration();
    builder.checker.report(
        Diagnostic::new(
            diagnostics::DUPLICATE_FIELD,
            format!("field `{text}` is {done} twice"),
        )
        .label(owner, field.span, "")
        .label(owner, first, format!("first {done} here")),
    );
}

/// The error for the fields of `definition`, the struct type `ty`, that
/// `given`, by field index, leaves out; `None` when it leaves out none.
fn missing_fields(
    builder: &builder::ThirBuilder<'_, '_, '_>,
    definition: DefId,
    ty: semantic_types::TypeId,
    given: &[Option<Span>],
) -> Option<String> {
    let missing: Vec<String> = model::program::field_names(builder.checker.modules, definition)
        .zip(given)
        .filter(|(_, given)| given.is_none())
        .map(|(name, _)| format!("`{name}`"))
        .collect();
    if missing.is_empty() {
        return None;
    }
    let fields = if missing.len() == 1 {
        "field"
    } else {
        "fields"
    };
    Some(format!(
        "missing {fields} {} in `{}`",
        missing.join(", "),
        builder.checker.type_text(ty)
    ))
}

/// Whether a value of `ty` has fields: a struct, a copy or one given an
/// open type, whose fields are read with what it is given.
pub(crate) fn has_fields(checker: &Checker<'_, '_>, ty: semantic_types::TypeId) -> bool {
    match checker.tables.types[ty] {
        semantic_types::Type::Struct { .. } => true,
        semantic_types::Type::Named { definition, .. } => matches!(
            model::program::entry(checker.modules, definition).kind,
            model::entries::EntryKind::Struct { .. }
        ),
        _ => false,
    }
}

/// `place.name`: the field `name` of `place`, a checked struct in a place.
pub(crate) fn check_field(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    place: Id<thir::Expr>,
    name: Ident,
) -> thir::Expr {
    let ty = builder.body.exprs[place].ty;
    let Some((index, field_type)) = field_index(builder, ty, name, None, |_| false) else {
        return thir::Expr::INVALID;
    };
    thir::Expr {
        ty: field_type,
        kind: thir::ExprKind::Field {
            value: place,
            index: index as u32,
        },
    }
}

/// The field's index in declaration order and its type, or `None` after
/// reporting an unknown field. `is_written` includes later fields so a
/// suggestion cannot name a field twice.
/// A struct given an open type has no copy holding its fields' types.
/// `part_types_given` reads them with the arguments available so far.
fn field_index(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    ty: semantic_types::TypeId,
    name: Ident,
    target: Option<Id<ast::Pattern>>,
    is_written: impl Fn(&str) -> bool,
) -> Option<(usize, semantic_types::TypeId)> {
    let (semantic_types::Type::Struct {
        definition,
        arguments,
    }
    | semantic_types::Type::Named {
        definition,
        arguments,
        ..
    }) = builder.checker.tables.types[ty]
    else {
        unreachable!("only a struct has fields")
    };
    // A field named on a value whose type was given, not written, as a
    // payload's binding is, reads the struct only here.
    let given = DeclarationCopy {
        definition,
        arguments,
    };
    builder.checker.read_declaration(given);
    let tree = &builder.checker.module().ast;
    let text = name.text(&tree.file);
    let modules = builder.checker.modules;
    let Some(index) =
        model::program::field_names(modules, definition).position(|field| field == text)
    else {
        let message = format!("`{}` has no field `{text}`", builder.checker.type_text(ty));
        let fields = model::program::field_names(modules, definition)
            .filter(|field| !is_written(field))
            .map(|field| (field, 0));
        let meant = nearest_name(text, fields).map(str::to_string);
        // In shorthand, replacing the field would also rename the local.
        let shorthand = target.is_some_and(|id| tree.patterns.span(id) == name.span);
        let diagnostic = builder.checker.unknown_diagnostic(
            diagnostics::UNKNOWN_FIELD,
            name.span,
            message,
            meant,
            (!shorthand).then_some(name.span),
        );
        builder.checker.report(diagnostic);
        return None;
    };
    let member = editor_facts::FactKind::Member {
        owner: definition,
        place: index as u32,
    };
    builder.checker.record(name.span, member);
    let parts = if let semantic_types::Type::Named { .. } = builder.checker.tables.types[ty] {
        builder.checker.part_types_given(given, name.span)
    } else {
        let types = &builder.checker.tables.types;
        types.declared_part_types(&types[ty])
    };
    let field = parts[index].expect("a field has a type");
    // A struct's layout counts what its fields hold, not which holds it,
    // so a field taken reads its own type.
    builder.checker.read_types(Some(field));
    Some((index, field))
}
