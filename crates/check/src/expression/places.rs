//! The dispatch for what reaches into a value: `value.field`,
//! `array[index]`, `&array[start..end]` and `reference.*`. Each asks the
//! type table what the value's type has (`elements`, `has_fields`,
//! `pointee`) and hands the work to the concept that owns it (`arrays.rs`,
//! `slices.rs`, `structs.rs`), reporting a type that has none. A value whose
//! type each copy decides gives a value each copy computes
//! (`Expr::UNDECIDED`).

use arena::Id;
use diagnostics::Diagnostic;
use model::editor_facts::FactKind;
use model::semantic_types::Integer;
use model::semantic_types::Type;
use model::semantic_types::TypeId;
use model::thir::Block;
use model::thir::Expr;
use model::thir::ExprKind;
use source::Span;
use tree::ast;
use tree::ast::Ident;
use tree::ast::WrittenRange;

use crate::builder;
use crate::concepts::arrays;
use crate::concepts::slices;
use crate::concepts::structs;
use crate::concepts::tuples;
use crate::expression::expected::Target;

/// Only the result type is available to the caller. In particular, borrowing
/// an indexed element must never make a temporary for an unsized array.
pub(crate) struct Projection {
    block: Id<Block>,
    array: arrays::PendingArray,
    access: Access,
}

enum Access {
    Index(Id<Expr>),
    Field(Ident),
}

impl builder::ThirBuilder<'_, '_, '_> {
    pub(crate) fn finish_projections(&mut self, pending: Vec<Projection>) -> bool {
        let mut valid = true;
        for projection in pending {
            // Each sibling can have its own error.
            valid &= source::grow_stack(|| {
                let block = projection.block;
                let outer = std::mem::replace(&mut self.block, block);
                let value = self.body.blocks[block].tail.expect("reserved operand");
                self.body.exprs[value] = projection.array.finish(self, self.body.exprs.span(value));
                let span = self.body.blocks.span(block);
                let result = self.project(value, None, projection.access, span);
                let valid = !result.is_invalid();
                self.body.blocks[block].tail = Some(self.body.add(result, span));
                self.block = outer;
                valid
            });
        }
        valid
    }

    #[inline(always)]
    fn projection_base(
        &mut self,
        value: Id<ast::Expr>,
    ) -> (Id<Expr>, Option<arrays::PendingArray>) {
        if !matches!(self.evaluation, builder::Evaluation::Unplaced(_)) {
            return (self.add_expr(value, None), None);
        }
        let mut pending = None;
        let checked = self
            .check_with_target(value, Target::Projected(&mut pending))
            .expect("a projection infers its operand");
        let checked = self.value_or_exit(value, checked);
        let span = self.checker.module().ast.exprs.span(value);
        (self.body.add(checked, span), pending)
    }

    #[inline(always)]
    fn project(
        &mut self,
        value: Id<Expr>,
        pending: Option<arrays::PendingArray>,
        access: Access,
        span: Span,
    ) -> Expr {
        let Some(array) = pending else {
            return match access {
                Access::Index(index) => self.indexed(value, index),
                Access::Field(field) => self.field_of(value, field),
            };
        };
        let builder::Evaluation::Unplaced(work) = &mut self.evaluation else {
            unreachable!("only an unplaced operand can defer its length")
        };
        let ty = match access {
            Access::Index(_) => array.element,
            Access::Field(_) => self.checker.tables.types.usize,
        };
        let block = self.body.add_empty_block(Some(self.block), span);
        self.body.blocks[block].tail = Some(value);
        work.push(Projection {
            block,
            array,
            access,
        });
        Expr {
            ty,
            kind: ExprKind::Block(block),
        }
    }

    /// `value.field`: a field of a struct, or of the struct a reference or
    /// typed raw pointer points to; or `len`, an array's, a slice's or a
    /// `&str`'s, read without going through a reference to it.
    pub(super) fn check_field(&mut self, value: Id<ast::Expr>, field: Ident, span: Span) -> Expr {
        let (value, pending) = self.projection_base(value);
        self.project(value, pending, Access::Field(field), span)
    }

    fn field_of(&mut self, value: Id<Expr>, field: Ident) -> Expr {
        let ty = self.member_type(value, field);
        let viewed = self.checker.tables.types[ty].pointee().unwrap_or(ty);
        let span = self.body.exprs.span(value);
        let types = &self.checker.tables.types;
        // `&str` has a length as a slice does: an address, then a length.
        if types[viewed].elements().is_some() || types[viewed].is_slice_shaped() {
            return arrays::check_length(self, value, viewed, field);
        }
        let tuple = matches!(types[viewed], Type::Tuple { .. });
        if tuple || structs::has_fields(self.checker, viewed) {
            let place = self.through_pointer(value, span);
            if self.body.exprs[place].ty == TypeId::INVALID {
                return Expr::INVALID; // reported: a raw pointer it cannot go through
            }
            if tuple {
                return tuples::check_tuple_part(self, place, field);
            }
            return structs::check_field(self, place, field);
        }
        if types[viewed].is_decided_per_copy() {
            return Expr::UNDECIDED;
        }
        if viewed == TypeId::INVALID {
            return self.failed_expr(TypeId::INVALID, &[value.into()]);
        }
        // Through a raw pointer, what it reaches is checked first.
        let place = self.through_pointer(value, span);
        let ty = self.body.exprs[place].ty;
        if ty != TypeId::INVALID {
            let message = format!("`{}` has no fields", self.checker.type_text(ty));
            self.checker
                .error(diagnostics::INVALID_OPERATION, message, field.span);
        }
        Expr::INVALID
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
        let (array, pending) = self.projection_base(array);
        let array = self.through_pointer(array, self.body.exprs.span(array));
        let index = self.add_expr(index, Some(self.checker.tables.types.usize));
        self.project(array, pending, Access::Index(index), span)
    }

    fn indexed(&mut self, array: Id<Expr>, index: Id<Expr>) -> Expr {
        let ty = self.body.exprs[array].ty;
        let types = &self.checker.tables.types;
        if let Some((element, length)) = types[ty].elements() {
            if arrays::valid_index(self, ty, index, length) {
                self.make_place(array);
                let kind = ExprKind::Index { array, index };
                return Expr { ty: element, kind };
            }
        } else if types[ty].is_decided_per_copy() {
            return Expr::UNDECIDED;
        } else if ty != TypeId::INVALID {
            let message = format!("`{}` cannot be indexed", self.checker.type_text(ty));
            let span = self.body.exprs.span(array);
            self.checker
                .error(diagnostics::INVALID_OPERATION, message, span);
        }
        self.failed_expr(TypeId::INVALID, &[array.into(), index.into()])
    }

    /// The integer type of the checked index `index`; `None` after an error,
    /// reported here for a type that is not an integer.
    pub(crate) fn integer_index(&mut self, index: Id<Expr>) -> Option<Integer> {
        let ty = self.body.exprs[index].ty;
        match self.checker.tables.types[ty] {
            Type::Integer(integer) => Some(integer),
            Type::Invalid => None,
            _ => {
                let message = format!(
                    "an index must be an integer, found `{}`",
                    self.checker.type_text(ty)
                );
                let span = self.body.exprs.span(index);
                self.checker
                    .error(diagnostics::TYPE_MISMATCH, message, span);
                None
            }
        }
    }

    /// `&array[start..end]`, `&mut` when `mutable`, where `indexed` is
    /// `array[start..end]`, its index a written range: a slice of an array
    /// or slice in a place, or of one a reference points to
    /// (`slices::check_slice`). A step is an error.
    pub(super) fn check_slice(&mut self, mutable: bool, indexed: Id<ast::Expr>) -> Expr {
        let tree = &self.checker.module().ast;
        let ast::Expr::Index {
            value: array,
            index: range,
        } = tree.exprs[indexed]
        else {
            unreachable!("the caller found an index")
        };
        let Some(WrittenRange {
            inclusive,
            start,
            end,
            step,
        }) = tree.written_range(range)
        else {
            unreachable!("the caller found a written range")
        };
        if let Some(step) = step {
            let step_span = tree.exprs.span(step);
            self.checker.error(
                diagnostics::INVALID_OPERATION,
                "a slice has no step",
                step_span,
            );
            return Expr::INVALID;
        }
        let array = self.add_expr(array, None);
        let array_span = self.body.exprs.span(array);
        // shortcut: a slice through a raw pointer holds no loan; allow it,
        // as `&p.*` is, when a program needs it.
        if let Type::RawPointer { .. } = self.checker.tables.types[self.body.exprs[array].ty] {
            self.checker
                .not_supported(array_span, "slices taken through raw pointers");
            return Expr::INVALID;
        }
        // Written `r[i..j]`, so a message names that, as `r[i]`.
        let array = self.through_pointer(array, tree.exprs.span(indexed));
        let ty = self.body.exprs[array].ty;
        let types = &self.checker.tables.types;
        if types[ty].elements().is_some() {
            return slices::check_slice(self, mutable, array, ty, [start, end], inclusive, range);
        }
        if types[ty].is_decided_per_copy() {
            // The ends are checked as any slice's.
            slices::check_slice_ends(self, [start, end], inclusive, ty, None, range);
            return Expr::UNDECIDED;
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
        let ty = self.body.exprs[reference].ty;
        let types = &self.checker.tables.types;
        if let Some(target) = types[ty].pointee() {
            return self.dereference(reference, target);
        }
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
            error = error.help(help, Vec::new());
        }
        self.checker.report(error);
        Expr::INVALID
    }

    /// `value`, the value before a `.`, checked, its type recorded at
    /// `field`, the name after the `.`, as what it is a member of
    /// (`FactKind::MemberOf`).
    pub(crate) fn add_member_owner(&mut self, value: Id<ast::Expr>, field: Ident) -> Id<Expr> {
        let value = self.add_expr(value, None);
        self.member_type(value, field);
        value
    }

    fn member_type(&mut self, value: Id<Expr>, field: Ident) -> TypeId {
        let ty = self.body.exprs[value].ty;
        self.checker
            .record_queried(field.span, FactKind::MemberOf(ty));
        ty
    }

    /// `value`, or what it refers to when it is a reference or a typed raw
    /// pointer, added at `span`: a field or an element is reached through
    /// the pointer, and a reference lent again lends what it refers to.
    pub(crate) fn through_pointer(&mut self, value: Id<Expr>, span: Span) -> Id<Expr> {
        let Some(target) = self.checker.tables.types[self.body.exprs[value].ty].pointee() else {
            return value;
        };
        let referred = self.dereference(value, target);
        self.body.add(referred, span)
    }

    /// What `reference`, whose type refers to `target`, refers to: a place.
    fn dereference(&mut self, reference: Id<Expr>, target: TypeId) -> Expr {
        let span = self.body.exprs.span(reference);
        // A pointer only names its target, which may hold it (`*Node` in
        // `Node`): reaching through it uses the target as a value, invalid
        // for a struct with an error, where lowering stops.
        let target = self.checker.value_type_at(target, span);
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
