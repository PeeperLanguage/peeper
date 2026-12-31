//! Structs: checking `struct { name: Type, ... }` declarations,
//! `Type::{ name = value, ... }` literals, `.{ name, ... }` patterns, and
//! reading a field, as in `point.x`. The checker gives a `Type::Struct`, an
//! `ExprKind::RecordLiteral` and one projection per field. The dispatch
//! in `expression/places.rs` decides which values have fields.

use crate::core::builder;
use arena::{Id, List};
use diagnostics::Diagnostic;
use ids::DefId;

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
use crate::core::destructure;
use crate::core::destructure::ShapeParts;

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
        // A struct held by value is checked here: one that holds
        // itself, however deep, is a cycle, as is one a reference
        // field reaches: a reference's target is a complete type.
        // A raw pointer's need not be (`resolve_type`).
        let ty = checker.resolve_value_type(tree.children.fields[field].ty);
        invalid |= ty == semantic_types::TypeId::INVALID;
        field_types.push(ty);
    }
    // Invalid when a field is, as an array is when its element
    // is, so no later phase lays out a field it cannot.
    if invalid {
        return semantic_types::TypeId::INVALID;
    }
    checker.define_members(named, field_types, |checker, field_types| {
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
    })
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
    let Some(definition) = struct_definition(builder.checker, ty, span) else {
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
        let Some((index, field_type)) = builder
            .checker
            .listed_field(ty, name, None, &|n| written.contains(n))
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

/// `.{ name, name as pattern, ... }`, the struct pattern at `span`,
/// taking apart `value`, a place of a struct: each field it names, read
/// from `value`, with the pattern written after `as`, or the field itself,
/// which gives its own name.
pub(crate) fn struct_parts(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    value: Id<thir::Expr>,
    items: List<ast::Pattern>,
    span: Span,
    definition: DefId,
) -> ShapeParts {
    let tree = &builder.checker.module().ast;
    let ty = builder.body.exprs[value].ty;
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
        let target = inner.unwrap_or(item);
        let found = builder
            .checker
            .listed_field(ty, field, Some(target), &|n| written.contains(n));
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
                tree.patterns.span(target),
            ))
        });
        shape.complete &= part.is_some();
        shape.parts.push((part, target));
    }
    if !rest && let Some(message) = missing_fields(builder, definition, ty, &named) {
        builder.checker.report(
            Diagnostic::new(diagnostics::MISSING_FIELD, message)
                .label(builder.checker.current_declaration(), span, "")
                .help("name each, or add `...` for the rest"),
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
pub(crate) fn struct_definition(
    checker: &mut Checker<'_, '_>,
    ty: semantic_types::TypeId,
    span: Span,
) -> Option<DefId> {
    if has_fields(checker, ty) {
        return Some(checker.read_declaration(ty));
    }
    if ty != semantic_types::TypeId::INVALID && !checker.tables.types[ty].is_decided_per_copy() {
        let message = format!("`{}` is not a struct", checker.type_text(ty));
        checker.error(diagnostics::TYPE_MISMATCH, message, span);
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
    let Some((index, field_type)) = builder.checker.resolve_field(ty, name, None, &|_| false)
    else {
        return thir::Expr::INVALID;
    };
    thir::Expr {
        ty: field_type,
        kind: thir::ExprKind::Field {
            value: place,
            index: index as u64,
        },
    }
}
