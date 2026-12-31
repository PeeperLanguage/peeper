//! Destructuring: taking a value apart into names, which cannot fail. A
//! shape, `( )`, `[ ]` or `.{ }`, names parts of the value, each read where
//! it is. A name is given the part, `_` skips it, and `...` stands for
//! the parts left out. A `let` takes a value apart this
//! way (`destructure`); a `match` takes it apart the same way and adds its
//! own tests (`pattern.rs`). Each concept answers for its own shape:
//! tuples, arrays and structs.

use std::mem;
use std::num;

use crate::observe::FactKind;
use arena::{Id, List};
use diagnostics::Diagnostic;
use model::semantic_types;
use model::thir;
use source::Span;
use tree::ast;

use super::builder;
use super::builder::Binding;
use super::concepts::arrays;
use super::concepts::structs;
use super::concepts::tuples;
use crate::Checker;

/// How the names a pattern gives are bound, as what holds the pattern says.
#[derive(Clone, Copy)]
pub(crate) struct Binds {
    /// `Some(mutable)` when each name is given a reference into the value,
    /// not the value itself, moved or copied as `let` would.
    pub(crate) lends: Option<bool>,
    /// Where the names are visible from (`thir::Variable::visible_from`): a
    /// `match` arm's block's start, or the end of a destructuring `let`.
    pub(crate) visible_from: u32,
}

/// The statements that give the names `target`, what a `let` takes the
/// value `value`, a place, apart into, as `binds` says: a name, `_`, or a
/// shape of the same, which cannot fail. `None` after an error, with each
/// name declared.
pub(crate) fn destructure(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    value: Id<thir::Expr>,
    target: Id<ast::Pattern>,
    binds: Binds,
) -> Option<Vec<Id<thir::Stmt>>> {
    let tree = &builder.checker.module().ast;
    let span = tree.patterns.span(target);
    let mut bind_name = |name, mutable| {
        let binding = bind(builder, value, binds, name, Binding::Declared { mutable });
        Some(vec![binding])
    };
    match tree.patterns[target] {
        ast::Pattern::Binding { mutable } => bind_name(ast::Ident { span }, mutable),
        ast::Pattern::Field {
            field,
            pattern: None,
        } => bind_name(field, false),
        ast::Pattern::Wildcard => {
            record_matched(builder, span, value);
            Some(Vec::new())
        }
        ast::Pattern::Struct(_) | ast::Pattern::Array(_) | ast::Pattern::Tuple(_) => {
            let shape = shape_parts(builder, value, target);
            let mut complete = shape.complete;
            let mut bindings = Vec::new();
            for (part, item) in shape.parts {
                let Some(part) = part else {
                    declare_unknown_names(builder, item, binds.visible_from, |_, _, mutable| {
                        Some(Binding::Declared { mutable })
                    });
                    continue;
                };
                match destructure(builder, part, item, binds) {
                    Some(given) => bindings.extend(given),
                    None => complete = false,
                }
            }
            complete.then_some(bindings)
        }
        // The parser reported it: a test, or no name where one goes.
        ast::Pattern::Invalid => None,
        ast::Pattern::Value(_)
        | ast::Pattern::Path { .. }
        | ast::Pattern::None
        | ast::Pattern::Present(_)
        | ast::Pattern::Field {
            pattern: Some(_), ..
        }
        | ast::Pattern::Rest => unreachable!("a `let` takes a value apart into names and shapes"),
    }
}

/// A repeated name keeps its first declaration, even if a field is missing.
pub(crate) struct ShapeParts {
    /// In source order. A pattern without a part still declares its names.
    pub(crate) parts: Vec<(Option<Id<thir::Expr>>, Id<ast::Pattern>)>,
    /// A shape can also be incomplete when a required field was left out.
    pub(crate) complete: bool,
}

impl ShapeParts {
    fn unplaced(pattern: Id<ast::Pattern>) -> Self {
        Self {
            parts: vec![(None, pattern)],
            complete: false,
        }
    }
}

/// Records that the pattern written at `pattern` matches `value`
/// (`FactKind::Matched`).
pub(crate) fn record_matched(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    pattern: Span,
    value: Id<thir::Expr>,
) {
    let ty = builder.body.exprs[value].ty;
    builder.checker.record(pattern, FactKind::Matched(ty));
}

/// What `shape`, a struct, array or tuple pattern, names of `value`, a
/// place: each concept answers for its own shape.
pub(crate) fn shape_parts(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    value: Id<thir::Expr>,
    shape: Id<ast::Pattern>,
) -> ShapeParts {
    let tree = &builder.checker.module().ast;
    let span = tree.patterns.span(shape);
    let ty = builder.body.exprs[value].ty;
    // An invalid type was reported. Each copy decides an open one.
    if ty == semantic_types::TypeId::INVALID
        || builder.checker.tables.types[ty].is_decided_per_copy()
    {
        return ShapeParts::unplaced(shape);
    }
    let parts = match tree.patterns[shape] {
        ast::Pattern::Struct(items) => {
            let Some(definition) = structs::struct_definition(builder.checker, ty, span) else {
                return ShapeParts::unplaced(shape);
            };
            record_matched(builder, span, value);
            return structs::struct_parts(builder, value, items, span, definition);
        }
        ast::Pattern::Array(items) => arrays::array_parts(builder, value, items),
        ast::Pattern::Tuple(items) => tuples::tuple_parts(builder, value, items),
        _ => unreachable!("a shape is a struct, array or tuple pattern"),
    };
    match parts {
        Ok(parts) => {
            record_matched(builder, span, value);
            parts
        }
        Err(error) => {
            builder
                .checker
                .report(error.label(builder.checker.current_declaration(), span, ""));
            ShapeParts::unplaced(shape)
        }
    }
}

/// A shape projects ordinary places. Inside a payload, all projections
/// stay part of the same tagged value until its names are set.
pub(crate) fn read_part(
    body: &mut thir::Body,
    value: Id<thir::Expr>,
    place: u64,
    ty: semantic_types::TypeId,
    span: Span,
) -> Id<thir::Expr> {
    let kind = match body.exprs[value].kind {
        thir::ExprKind::Part { .. } => thir::ExprKind::Part { value, place },
        _ => thir::ExprKind::Field {
            value,
            index: place,
        },
    };
    body.add(thir::Expr { ty, kind }, span)
}

/// Check the count before reading any parts. A `...` places the suffix
/// at the end. For an open array, only each copy knows the length, so
/// the initial check uses the written positions.
pub(crate) fn placed_parts(
    checker: &Checker<'_, '_>,
    body: &mut thir::Body,
    value: Id<thir::Expr>,
    items: List<ast::Pattern>,
    count: Option<u64>,
    part_name: &str,
    type_at: impl Fn(u64) -> semantic_types::TypeId,
) -> Result<ShapeParts, Diagnostic> {
    let tree = &checker.module().ast;
    let is_rest = |item: Id<ast::Pattern>| matches!(tree.patterns[item], ast::Pattern::Rest);
    let rest_count = tree
        .children
        .lists
        .items(items)
        .filter(|&item| is_rest(item))
        .count();
    let named = (items.len() - rest_count) as u64;
    let mut left_out = match count {
        Some(count) if named > count || rest_count == 0 && named < count => {
            let message = format!(
                "`{}` has {count} {part_name}{}, and this pattern names {named}",
                checker.type_text(body.exprs[value].ty),
                if count == 1 { "" } else { "s" },
            );
            let help = if named > count {
                "name fewer"
            } else {
                "name each, or add `...` for the rest"
            };
            return Err(Diagnostic::new(diagnostics::TYPE_MISMATCH, message).help(help));
        }
        Some(count) => count - named,
        None => 0,
    };
    let mut parts = Vec::with_capacity(named as usize);
    let mut place = 0;
    for item in tree.children.lists.items(items) {
        if is_rest(item) {
            // The parser reports extra `...` but keeps them for recovery.
            place += mem::take(&mut left_out);
            continue;
        }
        let part = read_part(body, value, place, type_at(place), tree.patterns.span(item));
        parts.push((Some(part), item));
        place += 1;
    }
    Ok(ShapeParts {
        parts,
        complete: true,
    })
}

/// The statement that declares `name` in the current block and sets it to
/// `value`, or to a reference into it, as `binds` says.
pub(crate) fn bind(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    value: Id<thir::Expr>,
    binds: Binds,
    name: ast::Ident,
    binding: Binding,
) -> Id<thir::Stmt> {
    let value = match binds.lends {
        None => value,
        Some(lend_mutably) => {
            let target = builder.body.exprs[value].ty;
            let ty = builder.checker.reference_type(lend_mutably, target);
            let borrow = thir::Expr {
                ty,
                kind: thir::ExprKind::Borrow(value),
            };
            builder.body.add(borrow, builder.body.exprs.span(value))
        }
    };
    let ty = builder.body.exprs[value].ty;
    let variable = builder.declare_block_variable(ty, name, binding, binds.visible_from);
    builder.body.add(
        thir::Stmt::Let {
            variable,
            value: Some(value),
        },
        name.span,
    )
}

/// Recover the names of an unplaced pattern in source order. A shorthand
/// field always binds. A bare name depends on the scope at that point.
pub(crate) fn declare_unknown_names(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    pattern: Id<ast::Pattern>,
    visible_from: u32,
    classify: impl Fn(&mut builder::ThirBuilder<'_, '_, '_>, Option<Span>, bool) -> Option<Binding>
    + Copy,
) {
    let tree = &builder.checker.module().ast;
    let (name, binding) = match tree.patterns[pattern] {
        ast::Pattern::Binding { mutable } => {
            let span = tree.patterns.span(pattern);
            (ast::Ident { span }, classify(builder, Some(span), mutable))
        }
        ast::Pattern::Field {
            field,
            pattern: None,
        } => (field, classify(builder, None, false)),
        ast::Pattern::Field {
            pattern: Some(inner),
            ..
        }
        | ast::Pattern::Path {
            inner: Some(inner), ..
        }
        | ast::Pattern::Present(inner) => {
            return declare_unknown_names(builder, inner, visible_from, classify);
        }
        ast::Pattern::Array(parts) | ast::Pattern::Tuple(parts) | ast::Pattern::Struct(parts) => {
            for part in tree.children.lists.items(parts) {
                declare_unknown_names(builder, part, visible_from, classify);
            }
            return;
        }
        ast::Pattern::Wildcard
        | ast::Pattern::None
        | ast::Pattern::Value(_)
        | ast::Pattern::Path { inner: None, .. }
        | ast::Pattern::Rest
        | ast::Pattern::Invalid => return,
    };
    if let Some(binding) = binding {
        builder.declare_block_variable(
            semantic_types::TypeId::INVALID,
            name,
            binding,
            visible_from,
        );
    }
}

/// The place or scalar constant shared by a pattern's tests and bindings.
#[derive(Clone, Copy)]
pub(crate) struct Subject {
    pub(crate) place: Id<thir::Expr>,
    /// `Some(mutable)` for a reference whose parts are lent to the bindings.
    pub(crate) lends: Option<bool>,
}

impl Subject {
    /// Without a test or binding, a simple place still needs an available root.
    pub(crate) fn locate_if_ignored(
        self,
        body: &mut thir::Body,
        bindings: &mut Vec<Id<thir::Stmt>>,
    ) {
        if bindings.is_empty()
            && matches!(
                body.exprs[self.place].kind,
                thir::ExprKind::Variable(_) | thir::ExprKind::Field { .. }
            )
        {
            bindings.push(body.add(thir::Stmt::Prepare(self.place), body.exprs.span(self.place)));
        }
    }
}

/// The value a value of the type `ty` gives to take apart, and
/// `Some(mutable)` when it is reached through a reference, which then lends
/// its parts instead of giving them.
pub(crate) fn reached(
    types: &semantic_types::Types,
    ty: semantic_types::TypeId,
) -> (semantic_types::TypeId, Option<bool>) {
    match types[ty] {
        semantic_types::Type::Reference { target, mutable } => (target, Some(mutable)),
        _ => (ty, None),
    }
}

/// Evaluate indexes and bounds checks once, even when no binding reads the place.
/// Keep scalar constants visible to pattern equality. A reference still lends its parts.
pub(crate) fn subject(
    builder: &mut builder::ThirBuilder<'_, '_, '_>,
    checked: Id<thir::Expr>,
    statements: &mut Vec<num::NonZeroU32>,
) -> Subject {
    let span = builder.body.exprs.span(checked);
    let ty = builder.body.exprs[checked].ty;
    let (value_type, lends) = reached(&builder.checker.tables.types, ty);
    let place = if let thir::ExprKind::Constant(_) = builder.body.exprs[checked].kind
        && builder.checker.tables.types[ty].compares_held()
    {
        checked
    } else if lends.is_none() && builder.reads_a_place(checked) {
        let root = builder.field_base(checked);
        if matches!(builder.body.exprs[root].kind, thir::ExprKind::Variable(_)) {
            checked
        } else {
            let prepare = builder.body.add(thir::Stmt::Prepare(checked), span);
            statements.push(prepare.into());
            let place = thir::Expr {
                ty,
                kind: thir::ExprKind::Prepared(prepare),
            };
            builder.body.add(place, span)
        }
    } else {
        builder.reborrow_in_place(checked);
        let (set, held) = builder.hold_in_block(checked);
        statements.push(set.into());
        if lends.is_some() {
            let target = thir::Expr {
                ty: value_type,
                kind: thir::ExprKind::Dereference(held),
            };
            builder.body.add(target, span)
        } else {
            held
        }
    };
    Subject { place, lends }
}
