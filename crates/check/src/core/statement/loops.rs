//! Checking `for` loops: over a range, an array or a slice, with their
//! loop variables and bodies.

use std::num::NonZeroU32;

use arena::Id;
use bigint::Limbs;
use diagnostics::Diagnostic;
use diagnostics::fix::Confidence;
use mir::constant;
use model::semantic_types::{Type, TypeId};
use model::thir::{Block, Expr, ExprKind, Stmt};
use source::Span;
use tree::ast;
use tree::ast::Ident;
use tree::operators::Precedence;

use crate::core::builder;
use crate::core::builder::Binding;
use crate::core::concepts::arrays;
use crate::core::destructure;
use crate::core::expression::borrows::Storage;
use crate::core::expression::expected::{Target, TypeContext};
use crate::core::statement::Paths;

const LOOP_INDEX: Binding = Binding::ReadOnly("loop index");
const LOOP_VALUE: Binding = Binding::ReadOnly("loop value");

impl builder::ThirBuilder<'_, '_, '_> {
    /// `close_block` for a loop's `body`, in which `break` and `continue`
    /// are allowed. A loop gives no value, so its body gives none either.
    pub(super) fn check_loop_body(
        &mut self,
        body: Id<ast::Block>,
        enclosing: (Id<Block>, usize),
        first: &[Id<Stmt>],
    ) -> Id<Block> {
        self.leave_targets.push(builder::LeaveTarget::Loop);
        let written = self.checker.module().ast.blocks[body];
        let body = self.close_block(
            written,
            enclosing,
            first,
            &mut Paths::new(Target::Known(TypeContext::Exact(TypeId::VOID))),
        );
        self.leave_targets.pop();
        body
    }

    /// `for value in range { body }` or `for index, value in range`, or
    /// `for start..end { body }` without a `value`, over the checked
    /// `range`, a `range[T]` (invalid after an error): `value` is a `T`.
    pub(super) fn check_for_range(
        &mut self,
        index: Option<Ident>,
        value: Option<Ident>,
        range: Id<Expr>,
        body: Id<ast::Block>,
    ) -> Stmt {
        let ty = self.body.exprs[range].ty;
        let element = match self.checker.tables.types[ty] {
            Type::Range { element, .. } => element,
            _ if self.checker.tables.types.is_open(ty) => TypeId::UNDECIDED,
            _ => TypeId::INVALID,
        };
        let enclosing = self.open_block(self.checker.module().ast.blocks.span(body));
        let start = self.body.blocks.span(self.block).start;
        let index = index.map(|index| {
            let usize = self.checker.tables.types.usize;
            self.declare_block_variable(usize, index, LOOP_INDEX, start)
        });
        let value =
            value.map(|value| self.declare_block_variable(element, value, LOOP_VALUE, start));
        let body = self.check_loop_body(body, enclosing, &[]);
        Stmt::ForRange {
            index,
            value,
            range,
            body,
        }
    }

    /// An array or slice loop stores the iterable once, then runs
    /// `for index in 0..items.len { let value = items[index]; body }`.
    /// When indexing goes through a loan, the binding borrows the element
    /// with the same permission as a written access.
    pub(super) fn check_for_in(
        &mut self,
        index: Option<Ident>,
        value: Ident,
        (written, iterable): (Id<ast::Expr>, Id<Expr>),
        body: Id<ast::Block>,
    ) -> Stmt {
        let items_type = self.body.exprs[iterable].ty;
        let types = &self.checker.tables.types;
        let (viewed, _) = destructure::reached(types, items_type);
        // Only a concrete copy knows how to iterate an open type.
        if matches!(types[items_type], Type::Range { .. }) || types[viewed].is_decided_per_copy() {
            return self.check_for_range(index, Some(value), iterable, body);
        }

        let stored = types[viewed].elements().is_some();
        let iterable = if stored {
            self.lend_elements(iterable)
        } else {
            self.reborrow_in_place(iterable);
            iterable
        };
        let span = self.body.exprs.span(iterable);
        let body_span = self.checker.module().ast.blocks.span(body);
        let whole = Span::new(span.start as usize, body_span.end as usize);
        let holder = self.body.add_empty_block(Some(self.block), whole);
        let outer = std::mem::replace(&mut self.block, holder);
        let (let_items, read) = self.hold_in_block(iterable);

        let usize = self.checker.tables.types.usize;
        let pointer_bits = self.checker.tables.types.target.pointer_bits;
        let mut constant = |number: u64| {
            let value = constant::Value::Integer(Limbs::new(pointer_bits, &[number]));
            let constant = Expr {
                ty: usize,
                kind: ExprKind::Constant(value),
            };
            self.body.add(constant, span)
        };
        let start = constant(0);
        let step = constant(1);
        let (array, end) = if stored {
            let place = self.through_pointer(read, span);
            let length = arrays::folded_length(self, place, viewed)
                .unwrap_or_else(|| arrays::read_length(self, place));
            (place, self.body.add(length, span))
        } else {
            if items_type != TypeId::INVALID {
                self.checker.not_supported(
                    span,
                    "`for` over values other than ranges, arrays and slices",
                );
            }
            // Keep checking the body with an invalid element.
            (read, constant(0))
        };
        let range = self.body.add(
            Expr {
                ty: (self.checker.tables.types.range(usize)).expect("`usize` is an integer"),
                kind: ExprKind::Range {
                    start,
                    end,
                    step,
                    inclusive: false,
                },
            },
            span,
        );
        let enclosing = self.open_block(body_span);
        let start = self.body.blocks.span(self.block).start;
        let counter = match index {
            Some(index) => self.declare_block_variable(usize, index, LOOP_INDEX, start),
            None => self.add_hidden_variable(usize, false, span),
        };
        let at = self.body.add(
            Expr {
                ty: usize,
                kind: ExprKind::Variable(counter),
            },
            span,
        );
        let access = if stored {
            arrays::index(self, array, at)
        } else {
            Expr::INVALID
        };
        let element = access.ty;
        let item = self.body.add(access, span);
        let lends = match self.place_root(item).1 {
            Some(storage @ Storage::Through(_)) => Some(self.can_write(storage)),
            _ => None,
        };
        if lends.is_none() && !self.checker.tables.types.is_copy(element) {
            self.report_element_move(viewed, element, written);
        }
        let binds = destructure::Binds {
            lends,
            visible_from: start,
        };
        let let_value = destructure::bind(self, item, binds, value, LOOP_VALUE);
        let body = self.check_loop_body(body, enclosing, &[let_value]);
        let range = self.body.add(
            Stmt::ForRange {
                index: None,
                value: Some(counter),
                range,
                body,
            },
            whole,
        );
        self.block = outer;
        let statements: [NonZeroU32; 2] = [let_items.into(), range.into()];
        self.body.blocks[holder].statements = self.body.children.lists.add(&statements);
        let holder = Expr {
            ty: TypeId::VOID,
            kind: ExprKind::Block(holder),
        };
        Stmt::Expression(self.body.add(holder, whole))
    }

    fn report_element_move(&mut self, array: TypeId, element: TypeId, written: Id<ast::Expr>) {
        let owner = self.checker.current_declaration();
        let tree = &self.checker.module().ast;
        let span = tree.exprs.span(written);
        let source = tree.file.slice(span);
        let borrow = if tree.exprs[written].precedence() < Precedence::Prefix {
            format!("&({source})")
        } else {
            format!("&{source}")
        };
        let array_text = self.checker.type_text(array);
        let element_text = self.checker.type_text(element);
        let diagnostic = Diagnostic::new(
            diagnostics::PARTIAL_MOVE,
            "cannot move an element out of its array",
        )
        .label(
            owner,
            span,
            format!("`for` takes each element of this `{array_text}`, and `{element_text}` moves"),
        )
        .fix(
            format!("loop over `{borrow}` for a reference to each element"),
            vec![self.checker.fix(span, borrow)],
            Confidence::Manual,
        );
        self.checker.report(diagnostic);
    }
}
