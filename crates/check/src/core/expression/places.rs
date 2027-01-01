//! The dispatch for what reaches into a value: `value.field`,
//! `array[index]`, `&array[start..end]` and `reference.*`. Each asks the
//! type table what the value's type has (`elements`, `fields`,
//! `pointee`) and hands the work to the concept that owns it (`arrays.rs`,
//! `slices.rs`, `structs.rs`), reporting a type that has none. A value whose
//! type each copy decides gives a value each copy computes
//! (`Expr::UNDECIDED`).

use super::borrows::Storage;
use crate::observe::{FactKind, Receiver};
use arena::Id;
use diagnostics::Diagnostic;
use diagnostics::fix::Confidence;
use diagnostics::fix::Fix;
use model::semantic_types::{Fields, Type, TypeId};
use model::thir::Local;
use model::thir::{Expr, ExprKind};
use source::Span;
use tree::ast;
use tree::ast::{Ident, WrittenRange};

use crate::core::builder;
use crate::core::concepts::arrays;
use crate::core::concepts::slices;
use crate::core::concepts::tuples;

impl builder::ThirBuilder<'_, '_, '_> {
    /// In `*p`, suggest `p.*` only if the caller can read or write through this reference.
    pub(crate) fn type_as_value(
        &self,
        ty: Id<ast::Type>,
        span: Span,
        accepts: impl FnOnce(TypeId, bool) -> bool,
    ) -> Diagnostic {
        let tree = &self.checker.module().ast;
        let owner = self.checker.current_declaration();
        let message = format!("`{}` is a type, not a value", tree.file.slice(span));
        let error = Diagnostic::new(diagnostics::INVALID_OPERATION, message).label(owner, span, "");
        if let ast::Type::Pointer {
            target: Some(target),
        } = tree.types[ty]
            && let ast::Type::Name = tree.types[target]
            && let name = tree.file.slice(tree.types.span(target))
            && let Some(binding) = self.local_binding(name)
            && let Local::Variable(variable) = binding.local
            && let Type::Reference { target, mutable } =
                self.checker.tables.types[self.body.variables[variable].ty]
            && accepts(target, mutable)
        {
            // Keep adjacent tokens separate in `return*p`.
            let star = Span {
                start: span.start,
                end: span.start + 1,
            };
            let edits = vec![
                self.checker.fix(star, "(".to_owned()),
                Fix::insert(owner, span.end, ".*)"),
            ];
            let help = format!("write `{name}.*` to use the value `{name}` points to");
            return error.fix(help, edits, Confidence::Manual);
        }
        error
    }

    /// `point.x` and `pair.0` select a field through a reference or typed
    /// pointer. Arrays, slices and strings handle `len` directly.
    pub(super) fn check_field(&mut self, value: Id<ast::Expr>, field: Ident) -> Expr {
        let value = self.add_expr(value, None);
        let ty = self.body.exprs[value].ty;
        let viewed = self.checker.tables.types.field_owner(ty);
        // A pointer can name `Box<Row>` before we know it has Row's fields.
        let checked = if matches!(self.checker.tables.types[viewed], Type::Named { .. }) {
            self.checked_pointee(value)
        } else {
            None
        };
        self.record_member_owner(field.span, value);
        let viewed = checked.unwrap_or(viewed);
        let types = &self.checker.tables.types;
        if types[viewed].is_decided_per_copy() {
            return Expr::UNDECIDED;
        }
        if viewed == TypeId::INVALID {
            return self.body.failed_expr(TypeId::INVALID, &[value.into()]);
        }
        let fields = resolve::fields(self.checker.modules, &types[viewed]);
        if matches!(fields, Fields::Length)
            && let Some(length) = arrays::check_length(self, value, viewed, field)
        {
            return length;
        }
        let target = checked.or_else(|| self.checked_pointee(value));
        let place = self.place_at(value, target, self.body.exprs.span(value));
        let owner = self.body.exprs[place].ty;
        let selected = match fields {
            // Even an invalid pointer read leaves `.len` with a known type.
            Fields::Length => return arrays::read_length(self, place),
            _ if owner == TypeId::INVALID => return Expr::INVALID,
            Fields::Numbered(_) => {
                tuples::resolve_tuple_part(self.checker, owner, field).inspect(|&(index, _)| {
                    let part = FactKind::Part {
                        tuple: owner,
                        place: index as u32,
                    };
                    self.checker.record(field.span, part);
                })
            }
            Fields::Named(_) => self.checker.resolve_field(owner, field, None, &|_| false),
            Fields::None => {
                let message = format!("`{}` has no fields", self.checker.type_text(owner));
                self.checker
                    .error(diagnostics::INVALID_OPERATION, message, field.span);
                return Expr::INVALID;
            }
        };
        let Some((index, ty)) = selected else {
            return Expr::INVALID;
        };
        Expr {
            ty,
            kind: ExprKind::Field {
                value: place,
                index: index as u64,
            },
        }
    }

    /// `array[index]`, written at `span`: an element of an array or slice
    /// in a place, or of one a reference or typed raw pointer points to. A
    /// written range slices, which only `&` does.
    pub(super) fn check_index(
        &mut self,
        array: Id<ast::Expr>,
        index: Id<ast::Expr>,
        span: Span,
    ) -> Expr {
        let tree = &self.checker.module().ast;
        if tree.written_range(index).is_some() {
            let message = format!("slicing borrows; write `&{}`", tree.file.slice(span));
            self.checker
                .error(diagnostics::INVALID_OPERATION, message, span);
            return Expr::INVALID;
        }
        let array = self.add_expr(array, None);
        let array = self.through_pointer(array, self.body.exprs.span(array));
        let index = self.add_expr(index, Some(self.checker.tables.types.usize));
        arrays::index(self, array, index)
    }

    /// Slice an array or slice, directly or through a reference (`slices::check_slice`).
    /// In `&mut r[i..j]`, `indexed` spans `r[i..j]` and `range` names `i..j`.
    pub(super) fn check_slice(
        &mut self,
        mutable: bool,
        source: Id<ast::Expr>,
        range: Id<ast::Expr>,
        written: WrittenRange,
        indexed: Span,
    ) -> Expr {
        if let Some(step) = written.step {
            let step_span = self.checker.module().ast.exprs.span(step);
            self.checker.error(
                diagnostics::INVALID_OPERATION,
                "a slice has no step",
                step_span,
            );
            return Expr::INVALID;
        }
        let array = self.add_expr(source, None);
        let array_span = self.body.exprs.span(array);
        // shortcut: a slice through a raw pointer holds no loan; allow it,
        // as `&p.*` is, when a program needs it.
        if let Type::RawPointer { .. } = self.checker.tables.types[self.body.exprs[array].ty] {
            self.checker
                .not_supported(array_span, "slices taken through raw pointers");
            return Expr::INVALID;
        }
        // Written `r[i..j]`, so a message names that, as `r[i]`.
        let array = self.through_pointer(array, indexed);
        let ty = self.body.exprs[array].ty;
        if let Some(elements) = arrays::indexed_elements(&self.checker.tables.types[ty]) {
            return slices::check_slice(
                self,
                mutable,
                array,
                elements,
                [written.start, written.end],
                written.inclusive,
                range,
            );
        }
        if ty != TypeId::INVALID {
            let message = format!("`{}` cannot be sliced", self.checker.type_text(ty));
            self.checker
                .error(diagnostics::INVALID_OPERATION, message, array_span);
        }
        Expr::INVALID
    }

    /// `reference.*`, written at `span`: the value a reference, an interface
    /// reference or a typed raw pointer points to.
    pub(super) fn check_dereference(&mut self, reference: Id<ast::Expr>, span: Span) -> Expr {
        let reference = self.add_expr(reference, None);
        if let Some(target) = self.checked_pointee(reference) {
            return self.dereference(reference, target);
        }
        let ty = self.body.exprs[reference].ty;
        let types = &self.checker.tables.types;
        if types[ty].is_decided_per_copy() {
            return Expr::UNDECIDED;
        }
        if ty == TypeId::INVALID {
            return Expr::INVALID;
        }
        let help = matches!(types[ty], Type::Slice { .. }).then(|| {
            let file = &self.checker.module().ast.file;
            slices::lend_again_help(file.slice(self.body.exprs.span(reference)))
        });
        let message = format!(
            "`.*` needs a reference or a typed raw pointer, found `{}`",
            self.checker.type_text(ty)
        );
        let owner = self.checker.current_declaration();
        let mut error =
            Diagnostic::new(diagnostics::INVALID_OPERATION, message).label(owner, span, "");
        if let Some(help) = help {
            error = error.help(help);
        }
        self.checker.report(error);
        Expr::INVALID
    }

    /// `value`, the value before a `.`, checked, its type recorded at
    /// `field`, the name after the `.`, as what it is a member of
    /// (`FactKind::Receiver`).
    pub(crate) fn add_member_owner(&mut self, value: Id<ast::Expr>, field: Ident) -> Id<Expr> {
        let value = self.add_expr(value, None);
        self.record_member_owner(field.span, value);
        value
    }

    /// Before the name is known, a dot can have different targets.
    /// `type P *S` keeps P's own methods even when S needs an unsafe access.
    pub(crate) fn member_receiver(&self, value: Id<Expr>, ty: TypeId) -> Receiver {
        let types = &self.checker.tables.types;
        let raw = matches!(types[ty], Type::RawPointer { .. });
        let mut field_owner = types.field_owner(ty);
        let mut method_owner = types.method_target(ty).unwrap_or(ty);
        if raw && !self.in_unsafe {
            method_owner = ty;
            if arrays::folded_length(self, value, field_owner).is_none() {
                field_owner = ty;
            }
        }
        // As in place_root, a raw pointer ends the enclosing borrow's reach.
        let storage = if raw && method_owner != ty {
            Some(Storage::Through(value))
        } else {
            self.place_root(value).1
        };
        Receiver {
            ty,
            field_owner,
            method_owner,
            writable: storage.is_none_or(|s| self.can_write(s)),
            indirect: matches!(storage, Some(Storage::Through(_))),
        }
    }

    /// `*Node` can name an unfinished type. Resolve it on access, before
    /// deciding whether the operation needs to read through the pointer.
    fn checked_pointee(&mut self, value: Id<Expr>) -> Option<TypeId> {
        let target = self.checker.tables.types[self.body.exprs[value].ty].pointee()?;
        let span = self.body.exprs.span(value);
        Some(self.checker.value_type_at(target, span))
    }

    /// `value`, or what it refers to when it is a reference or a typed raw
    /// pointer, added at `span`: a field or an element is reached through
    /// the pointer, and a reference lent again lends what it refers to.
    pub(crate) fn through_pointer(&mut self, value: Id<Expr>, span: Span) -> Id<Expr> {
        let target = self.checked_pointee(value);
        self.place_at(value, target, span)
    }

    /// Follow an already checked pointer only when the value is needed.
    fn place_at(&mut self, value: Id<Expr>, target: Option<TypeId>, span: Span) -> Id<Expr> {
        let Some(target) = target else {
            return value;
        };
        let referred = self.dereference(value, target);
        self.body.add(referred, span)
    }

    /// What `reference`, whose type refers to `target`, refers to: a place.
    fn dereference(&mut self, reference: Id<Expr>, target: TypeId) -> Expr {
        let span = self.body.exprs.span(reference);
        let ty = match self.checker.tables.types[self.body.exprs[reference].ty] {
            Type::RawPointer { .. } if target != TypeId::INVALID => {
                if !self.in_unsafe {
                    self.checker.error(
                        diagnostics::UNSAFE_OPERATION,
                        "following a raw pointer is allowed only in `unsafe` code",
                        span,
                    );
                }
                let held = self.checker.reached_through_pointer(target, span);
                held.unwrap_or(TypeId::INVALID)
            }
            _ => target,
        };
        self.make_place(reference);
        Expr {
            ty,
            kind: ExprKind::Dereference(reference),
        }
    }
}
