//! Lowering blocks and statements: scope ends, loops, and each statement
//! kind.

use arena::Id;
use model::layout;
use model::semantic_types::TypeId;
use model::thir;
use source::Span;

use crate::Loop;
use crate::Lowering;
use crate::Value;

impl Lowering<'_> {
    /// Lowers the statements of `block`, whose slots start at `start` in
    /// `declared`, then its tail, whose value is stored `into` the place
    /// given, if any, before the block's slots end.
    pub(super) fn lower_block(
        &mut self,
        block: Id<thir::Block>,
        start: usize,
        into: Option<mir::Place>,
    ) -> Option<()> {
        let scope = self.debug_scope_of(block);
        let outer = std::mem::replace(&mut self.debug_scope, scope);
        let thir::Block {
            statements, tail, ..
        } = self.thir.blocks[block];
        for statement in self.thir.children.lists.items(statements) {
            self.lower_statement(statement)?;
        }
        if let Some(tail) = tail
            && !self.lower_incomplete(tail)?
        {
            let temporaries = self.declared.len();
            match into {
                Some(place) if !self.thir.never_arrives(tail) => {
                    self.lower_store(tail, place, self.thir.exprs.span(tail))?;
                }
                _ => self.lower_dropped(tail, temporaries)?,
            }
        }
        // A slot is borrowed only inside its block, so its borrows are all
        // lowered by now.
        self.close_scopes(start, self.thir.blocks.span(block)); // at the `}`
        self.debug_scope = outer;
        Some(())
    }

    /// Stores the value of `value` at `place`, with one store at `span`
    /// for a value in a register that is not a block's or an `if`'s, whose
    /// ways store their own.
    pub(super) fn lower_store(
        &mut self,
        value: Id<thir::Expr>,
        place: mir::Place,
        span: Span,
    ) -> Option<()> {
        let thir::Expr { ty, kind } = &self.thir.exprs[value];
        if self.class(*ty).is_none()
            || matches!(kind, thir::ExprKind::Block(_) | thir::ExprKind::If { .. })
        {
            return self.lower_into(value, place);
        }
        let value = Value::Register(self.lower_expr(value)?.register());
        self.put(place, value, *ty, span);
        Some(())
    }

    /// Computes `value`, whose value is not used, after the slots up to
    /// `temporaries` in `declared`.
    pub(super) fn lower_dropped(
        &mut self,
        value: Id<thir::Expr>,
        temporaries: usize,
    ) -> Option<()> {
        let (place, moved) = match self.lower_branch(value)? {
            Some(Value::Memory(place)) => (place, None),
            Some(Value::Moving(place, read)) => (place.clone(), Some((place, read))),
            Some(Value::Register(_) | Value::Nothing) => return Some(()),
            None => {
                // An early exit already ended its temporaries.
                self.declared.truncate(temporaries);
                return Some(());
            }
        };
        // No load or copy would otherwise tell flow about this read.
        let ty = self.thir.exprs[value].ty;
        let (size, _) = layout::layout(self.types, ty);
        let read = mir::InstructionKind::Read { place, size };
        let first = self.mir.instructions.len();
        self.emit(read, self.thir.exprs.span(value));
        if let Some((place, span)) = moved {
            self.mark_moved(first, place, ty, span);
        }
        Some(())
    }

    /// Writes the `Dead`s of the slots from `start` on in `declared`,
    /// newest first, at `span`.
    pub(super) fn emit_scope_ends(&mut self, start: usize, span: Span) {
        for index in (start..self.declared.len()).rev() {
            let slot = self.declared[index];
            self.emit(mir::InstructionKind::Dead(slot), span);
        }
    }

    /// Puts `slot` in scope after the temporaries it keeps (`kept`), so
    /// they end just after it.
    pub(super) fn declare(&mut self, slot: Id<mir::Slot>) {
        let kept = std::mem::take(&mut self.kept[slot.index()]);
        self.declared.extend(kept);
        self.declared.push(slot);
    }

    /// Ends the slots from `start` on in `declared` at the last character
    /// of `ending`, the code they end with (a block's `}`, a statement's
    /// `;`), and forgets them: the code after does not have them.
    pub(super) fn close_scopes(&mut self, start: usize, ending: Span) {
        let end = ending.end as usize;
        self.emit_scope_ends(start, Span::new(end - 1, end));
        self.declared.truncate(start);
    }

    /// Lowers the statements of `body`, one pass of the loop `targets`,
    /// then goes to its next pass.
    pub(super) fn lower_loop_body(&mut self, body: Id<thir::Block>, targets: Loop) -> Option<()> {
        let Loop { next, declared, .. } = targets;
        self.loops.push(targets);
        self.lower_block(body, declared, None)?;
        self.loops.pop();
        self.finish(mir::Terminator::Jump(next));
        Some(())
    }

    /// Computes the return value and ends the scopes it leaves.
    pub(super) fn lower_return(
        &mut self,
        value: Option<Id<thir::Expr>>,
        span: Span,
    ) -> Option<mir::Terminator> {
        let value = match value {
            Some(value) if !self.lower_incomplete(value)? => self.lower_result(value)?,
            _ => None,
        };
        self.emit_scope_ends(0, span);
        Some(mir::Terminator::Return { value, span })
    }

    /// Computes `value`, what the body returns: in a register, given, or
    /// where a result kept in memory goes.
    pub(super) fn lower_result(&mut self, value: Id<thir::Expr>) -> Option<Option<mir::Operand>> {
        if let Some(mir::Passing::Memory { .. }) = self.mir.signature.result {
            let result = mir::Place {
                root: mir::Root::Result,
                steps: Box::default(),
            };
            self.lower_into(value, result)?;
            return Some(None);
        }
        match self.lower_expr(value)? {
            Value::Register(operand) => Some(Some(operand)),
            Value::Nothing => Some(None),
            Value::Memory(_) | Value::Moving(..) => {
                unreachable!("a value kept in memory is given there")
            }
        }
    }

    #[deny(
        clippy::wildcard_enum_match_arm,
        clippy::match_wildcard_for_single_variants
    )]
    fn lower_statement(&mut self, statement: Id<thir::Stmt>) -> Option<()> {
        // Blocks in blocks and long `else if` chains are a deep recursion.
        source::grow_stack(|| {
            let span = self.thir.stmts.span(statement);
            // The temporaries the statement makes come after this in `declared`;
            // they end with it.
            let temporaries = self.declared.len();
            if self.thir.has_errors {
                let value = match self.thir.stmts[statement] {
                    thir::Stmt::Let { value, .. } => value,
                    thir::Stmt::Expression(value)
                    | thir::Stmt::Prepare(value)
                    | thir::Stmt::Move { place: value, .. } => Some(value),
                    thir::Stmt::Loop { condition, .. } => condition,
                    thir::Stmt::ForRange { range, .. } => Some(range),
                };
                if let Some(value) = value
                    && self.lower_incomplete(value)?
                {
                    return Some(());
                }
            }
            match self.thir.stmts[statement] {
                thir::Stmt::Let { variable, value } => {
                    if self.thir.has_errors && self.thir.variables[variable].ty == TypeId::INVALID {
                        return Some(());
                    }
                    let declared = self.slot_of(variable);
                    // In scope before its value, which a leave partway
                    // through ends it with; the value's temporaries end first.
                    self.declare(declared);
                    let temporaries = self.declared.len();
                    if let Some(value) = value {
                        // The statement's span, as an assignment's: a
                        // warning underlines the whole `let`.
                        self.lower_store(value, mir::Place::whole(declared), span)?;
                    }
                    self.close_scopes(temporaries, span);
                    return Some(());
                }
                thir::Stmt::Expression(value) => {
                    self.thir.visit_statement_effects(
                        value,
                        self.types,
                        &mut |effect| match effect {
                            thir::StatementEffect::Read(variable, at) => {
                                let place = mir::Place::whole(self.slot_of(variable));
                                self.read_in_place(place, self.thir.variables[variable].ty, at);
                                Some(())
                            }
                            thir::StatementEffect::Evaluate(part) => {
                                self.lower_dropped(part, temporaries)
                            }
                        },
                    )?;
                }
                thir::Stmt::Prepare(value) => {
                    let place = self.place_of(value)?;
                    self.emit(mir::InstructionKind::Locate(place.clone()), span);
                    self.prepared.insert(statement.index(), place);
                    return Some(()); // the place's temporaries live through its uses
                }
                thir::Stmt::Move { place, bindings } => {
                    let first = self.mir.instructions.len();
                    for binding in self.thir.children.lists.items(bindings) {
                        self.lower_statement(binding)?;
                    }
                    let ty = self.thir.exprs[place].ty;
                    let source = self.place_of(place)?;
                    if self.moves_out(&source, ty) {
                        self.mark_moved(first, source, ty, span);
                    }
                    return Some(());
                }
                thir::Stmt::Loop { condition, body } => {
                    // `for {}` starts each pass at its body; `for condition {}`
                    // tests the condition first.
                    let start = self.new_block(span);
                    self.finish(mir::Terminator::Jump(start));
                    self.block = start;
                    let exit = self.new_block(span);
                    if let Some(condition) = condition {
                        let condition_span = self.thir.exprs.span(condition);
                        let condition = self.lower_expr(condition)?.register();
                        // As an `if` condition's, in each pass.
                        self.close_scopes(temporaries, condition_span);
                        let then = self.new_block(self.thir.blocks.span(body));
                        self.finish(mir::Terminator::Branch {
                            condition,
                            span: condition_span,
                            then,
                            otherwise: exit,
                        });
                        self.block = then;
                    }
                    let targets = Loop {
                        next: start,
                        exit,
                        declared: self.declared.len(),
                    };
                    self.lower_loop_body(body, targets)?;
                    self.block = exit;
                }
                thir::Stmt::ForRange { .. } => self.lower_for_range(statement)?,
            }
            self.close_scopes(temporaries, span);
            Some(())
        })
    }
}
