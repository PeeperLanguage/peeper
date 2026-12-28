//! The loan check's errors: each access a line makes and those a loan in
//! use forbids, with their labels; what a `return` hands back; stores
//! behind a pointer; and function tables of a body that stores.

use std::collections::VecDeque;

use arena::Id;
use diagnostics::Diagnostic;
use ids::DeclarationCopy;
use source::Span;

use crate::Bits;
use crate::loans::Holder;
use crate::loans::Loan;
use crate::loans::LoanSummary;
use crate::loans::Loans;
use crate::loans::ParameterLoan;
use crate::loans::ParameterStore;
use crate::loans::Path;
use crate::loans::holder_ids;
use crate::loans::holders::Borrowed;
use crate::loans::holders::Held;
use crate::loans::holders::HolderOf;
use crate::loans::holders::Lent;
use crate::loans::passes::StoreBehindPointer;
use crate::loans::two_phase::Reservation;

/// Adds to `diagnostics` an error for each table of function addresses
/// `body` makes, as a function value or an interface's methods, that holds
/// a function whose summary stores through a parameter: a call through an
/// address has no summary, so the caller would not see the stores. It is
/// reported once, where code that runs first uses it; a use in code that
/// never runs is not (the unreachable-code check warns there).
pub(super) fn function_value_errors<'b>(
    body: &mir::Body,
    summary_of: &dyn Fn(DeclarationCopy) -> Option<&'b LoanSummary>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let stores = |&(function, _): &(DeclarationCopy, _)| {
        summary_of(function).is_some_and(|summary| !summary.stores.is_empty())
    };
    // The first use of each table that holds one, by global index.
    let mut used: Vec<Option<Option<Span>>> = (body.globals.iter())
        .map(|global| match global {
            mir::Global::Functions(functions) if functions.iter().any(stores) => Some(None),
            _ => None,
        })
        .collect();
    if used.iter().all(Option::is_none) {
        return;
    }
    let mut note = |operand, span| {
        if let mir::Operand::Global(index) = operand
            && let Some(first @ None) = &mut used[index as usize]
        {
            *first = Some(span);
        }
    };
    let reachable = body.reachable();
    for block in body.blocks.ids().filter(|block| reachable[block.index()]) {
        for id in body.lists.items(body.blocks[block].instructions) {
            let span = body.instructions.span(id);
            body.instructions[id]
                .kind
                .operands(|operand| note(operand, span));
        }
        if let mir::Terminator::Return {
            value: Some(value),
            span,
        } = body.blocks[block].terminator
        {
            note(value, span);
        }
    }
    let owner = body.declaration;
    for span in used.into_iter().flatten().flatten() {
        let message = "a function that stores a reference through a parameter cannot be called through its address";
        let error = Diagnostic::new(diagnostics::NOT_SUPPORTED, message)
            .label(owner, span, "")
            .note("a call through an address does not see what the function stores");
        diagnostics.push(error);
    }
}

/// What an instruction does to a place, as the loan rules see it.
pub(super) struct Access<'p> {
    pub(super) kind: mir::AccessKind,
    pub(super) place: mir::PlaceRef<'p>,
    width: Option<u64>,     // how many bytes from the place; `None`: all there are
    subject: &'static str,  // what is done to: "" (the place) or "address of "
    event: &'static str,    // for the message: "changed", "read", ...
    label: &'static str,    // where it is done: "read", "address taken", ...
    pub(super) reads: bool, // only reads it, which a shared loan allows
    own_storage: bool,      // only its own storage, excluding pointees
    span: Span,
}

impl<'b> Loans<'b> {
    /// `error` with a label where `holder`, whose loan it breaks, is next used
    /// along the nearest path that does not set it again. A reference
    /// used only by the call has no later use to show.
    fn label_later_use(
        &self,
        error: Diagnostic,
        holder: Id<Holder>,
        after: Path<'_>,
    ) -> Diagnostic {
        let owner = self.holders.body.declaration;
        let body = self.holders.body;
        let mut seen = vec![false; body.blocks.len()];
        let mut pending = VecDeque::from([after]);
        let later = 'search: {
            'paths: while let Some(path) = pending.pop_front() {
                for &id in path.ids {
                    let mut used = false;
                    self.holders
                        .uses(id, |used_holder| used |= used_holder == holder);
                    if used {
                        break 'search body.instructions.span(id);
                    }
                    if self.holders.defines(id).contains(&holder.index()) {
                        continue 'paths; // set again: this path does not use it
                    }
                }
                let Some(block) = path.end else { continue };
                if let Some((returned, span)) = self.holders.returned_holders(block)
                    && returned.contains(&holder.index())
                {
                    break 'search span;
                }
                for target in body.blocks[block].terminator.targets() {
                    if !std::mem::replace(&mut seen[target.index()], true) {
                        pending.push_back(Path {
                            ids: &self.lines[target.index()],
                            end: Some(target),
                        });
                    }
                }
            }
            return error;
        };
        // The words of the holder's slot holder, of the borrow that gives
        // it, or a reference's.
        let words = match self.holders.holder_of(holder) {
            HolderOf::Slot { slot, index } => body.slots[slot].holders[index].words,
            HolderOf::Value(instruction) => match &body.instructions[instruction].kind {
                mir::InstructionKind::Borrow { words, .. } => words,
                _ => &mir::REFERENCE_WORDS,
            },
            HolderOf::Result | HolderOf::Pointee => &mir::REFERENCE_WORDS,
        };
        // One use can read several references or a choice between them.
        let message = format!("{} used later here", words.noun);
        if error
            .labels
            .iter()
            .any(|label| label.at.span == later && label.message == message)
        {
            return error;
        }
        error.label(owner, later, message)
    }

    /// Adds to `errors` those of the `return` at `span`, whose value, named
    /// by `returned` ("a reference into"), holds `loans`: one for each loan
    /// not yet `reported` of the function's own storage (a borrow not
    /// through a pointer), or of a parameter its origins do not name.
    pub(super) fn return_errors(
        &self,
        returned: &str,
        span: Span,
        loans: &[Id<Loan>],
        reported: &mut Bits<Loan>,
        errors: &mut Vec<(u32, Diagnostic)>,
    ) {
        let owner = self.holders.body.declaration;
        for &loan in loans {
            if reported.has(loan) {
                continue;
            }
            let error = match self.holders.lent(loan) {
                Lent::Borrow(borrow) => {
                    let Some(slot) = borrow.own_slot() else {
                        continue;
                    };
                    if !self.holders.ended.has(slot) {
                        continue;
                    }
                    let name = crate::slot_name(self.holders.body, slot);
                    let message = format!(
                        "returns {returned} {name}, which is gone once the function returns"
                    );
                    let error = Diagnostic::new(diagnostics::LOCAL_ADDRESS_RETURNED, message)
                        .label(owner, span, "");
                    // A borrow inside the `return` is already shown.
                    // shortcut: the renderer draws a second label on one line
                    // a line too high; label it too once that is fixed.
                    let made = self.holders.body.instructions.span(borrow.instruction);
                    if made.start < span.start || made.end > span.end {
                        error.label(owner, made, format!("{} made here", borrow.words.noun))
                    } else {
                        error
                    }
                }
                Lent::Parameter(parameter) => {
                    if (self.holders.body.signature.origins).contains(&parameter.of.position) {
                        continue;
                    }
                    let slot = parameter.of.slot();
                    // One error for the parameter, whichever of its loans.
                    for holder in holder_ids(self.holders.holders_of_slot(slot)) {
                        for loan in self.holders.parameter_loans(holder) {
                            reported.set(loan);
                        }
                    }
                    let name = crate::slot_name(self.holders.body, slot);
                    let message = format!("returns {returned} {name}, which `in` does not name");
                    Diagnostic::new(diagnostics::INVALID_RETURN, message)
                        .label(owner, span, "")
                        .help(format!("add {name} to `in`"), Vec::new())
                }
            };
            reported.set(loan);
            errors.push((span.start, error));
        }
    }

    /// Checks the stores the instruction `id` makes behind a pointer
    /// (`Holders::stores_behind_pointers`): adds to `errors` the first one
    /// refused, and to `stores` each through a parameter, for the summary.
    /// A store where neither a variable here nor what a parameter points to
    /// is cannot be followed (T0043); one into what a parameter points to
    /// may not hold the function's own storage, gone once it returns
    /// (T0036), nor that parameter's own loan, which would make what it
    /// points to hold itself (T0007).
    pub(super) fn check_stores(
        &self,
        indirect: &[StoreBehindPointer],
        id: Id<mir::Instruction>,
        errors: &mut Vec<(u32, Diagnostic)>,
        stores: &mut Vec<ParameterStore>,
    ) {
        let owner = self.holders.body.declaration;
        let holders = &self.holders;
        let span = holders.body.instructions.span(id);
        for StoreBehindPointer { reached, loans } in indirect {
            let Some(reached) = reached else {
                let message = "storing a reference here is not supported";
                let note = "the loan check follows a store only into a variable of this function or into what a parameter points to";
                let error = Diagnostic::new(diagnostics::NOT_SUPPORTED, message)
                    .label(owner, span, "")
                    .note(note);
                errors.push((span.start, error));
                return;
            };
            for &into in &reached.parameters {
                for &loan in loans {
                    let error = match holders.lent(loan) {
                        Lent::Parameter(lent)
                            if lent
                                == (ParameterLoan {
                                    of: into,
                                    pointee: false,
                                }) =>
                        {
                            let name = crate::slot_name(holders.body, into.slot());
                            let message = format!("stores {name} in what {name} points to");
                            Diagnostic::new(diagnostics::INVALID_ASSIGNMENT, message)
                                .label(owner, span, "")
                                .note("what it points to would then hold a reference to itself")
                        }
                        Lent::Parameter(lent) => {
                            stores.push(ParameterStore { into, loan: lent });
                            continue;
                        }
                        Lent::Borrow(borrow) => {
                            let Some(slot) = borrow.own_slot() else {
                                continue;
                            };
                            let name = crate::slot_name(holders.body, slot);
                            let into = crate::slot_name(holders.body, into.slot());
                            let words = borrow.words;
                            let message = format!(
                                "stores a {} {} {name} in what {into} points to, which outlives it",
                                words.noun, words.to
                            );
                            Diagnostic::new(diagnostics::LOCAL_ADDRESS_RETURNED, message)
                                .label(owner, span, "")
                        }
                    };
                    errors.push((span.start, error));
                    return;
                }
            }
        }
    }

    /// What the instruction `id` does to places: a copy reads one and
    /// changes another. A reserved `&mut` borrow only reserves its place,
    /// so it is checked as a shared borrow.
    pub(super) fn accesses(&self, id: Id<mir::Instruction>) -> [Option<Access<'b>>; 2] {
        let span = self.holders.body.instructions.span(id);
        let kind = &self.holders.body.instructions[id].kind;
        let mut accesses = [None, None];
        let mut next = accesses.iter_mut();
        kind.accesses(|access| {
            let on = |event, reads, own_storage| Access {
                kind: access.kind,
                place: access.place,
                width: access.width(self.holders.pointer_bytes),
                subject: "",
                event,
                label: event,
                reads,
                own_storage,
                span,
            };
            let found = match access.kind {
                mir::AccessKind::Locate => {
                    // Finding `p.*.x` reads the pointer in `p`, leaving a loan of `p.*.y` alone.
                    let Some(last) = access.place.steps.iter().rposition(mir::Step::is_through)
                    else {
                        return;
                    };
                    let mut pointer = on("read", true, true);
                    pointer.place.steps = &access.place.steps[..last];
                    pointer.width = Some(self.holders.pointer_bytes);
                    pointer
                }
                mir::AccessKind::Read => on("read", true, false),
                mir::AccessKind::Write => on("changed", false, true),
                mir::AccessKind::Move => on("moved", false, false),
                mir::AccessKind::End => on("gone", false, true),
                mir::AccessKind::Borrow { mutable: false } => on("borrowed", true, false),
                mir::AccessKind::Borrow { mutable: true } => {
                    let borrow = self.holders.borrowed(id);
                    let reserves = self.reserved[self.holders.loan(id).index()].is_some();
                    on(borrow.words.mutably_borrowed, reserves, false)
                }
                // `@x` can write `x`, so no reference to it may be in use; it
                // looks like no borrow, so the message names the address.
                mir::AccessKind::Address => Access {
                    subject: "address of ",
                    event: "being taken",
                    label: "address taken",
                    ..on("", false, false)
                },
            };
            *next
                .next()
                .expect("an instruction touches at most two places") = Some(found);
        });
        accesses
    }

    /// A loan may have several live holders. Report its origin only once.
    pub(super) fn broken_loans(
        &self,
        access: &Access,
        held: &Held,
        live: &Bits<Holder>,
        skip: &dyn Fn(Id<Holder>, Id<Loan>) -> bool,
        reported: &mut Bits<Loan>,
    ) -> impl Iterator<Item = (Id<Holder>, Borrowed<'b>)> {
        held.pairs.iter().filter_map(move |&(holder, loan)| {
            let mir::Root::Slot(slot) = access.place.root else {
                return None; // memory no loan names
            };
            if !live.has(holder) || skip(holder, loan) || reported.has(loan) {
                return None;
            }
            let Lent::Borrow(borrow) = self.holders.lent(loan) else {
                return None; // what the caller lent conflicts with nothing here
            };
            // A reserved loan acts as a shared one until its call.
            let exclusive = borrow.mutable && self.reserved[loan.index()].is_none();
            if borrow.place.root != access.place.root || access.reads && !exclusive {
                return None;
            }
            // Even a slice with no elements must not outlive its storage.
            let breaks = if matches!(access.kind, mir::AccessKind::End) {
                borrow.own_slot() == Some(slot)
            } else {
                self.holders
                    .overlaps(access.place.steps, access.width, access.own_storage, borrow)
            };
            if !breaks {
                return None;
            }
            reported.set(loan);
            Some((holder, borrow))
        })
    }

    pub(super) fn loan_error(
        &self,
        access: &Access,
        conflicts: &[(Id<Holder>, Borrowed<'b>, Path<'_>)],
    ) -> Diagnostic {
        let body = self.holders.body;
        let owner = body.declaration;
        let mir::Root::Slot(slot) = access.place.root else {
            unreachable!("only slots can have conflicting loans")
        };
        let name = crate::slot_name(body, slot);
        let (subject, event) = (access.subject, access.event);
        let first = conflicts[0].1;
        let (noun, to) = (first.words.noun, first.words.to);
        let message = if conflicts.len() == 1 {
            let kind = if first.mutable {
                format!("a {} {noun}", first.words.writable)
            } else {
                format!("a {noun}")
            };
            format!("{subject}{name} is {event} while {kind} {to} it is still in use")
        } else {
            format!("{name} is {event} while it is still borrowed")
        };
        let mut error = Diagnostic::new(diagnostics::BORROW_CONFLICT, message).label(
            owner,
            access.span,
            format!("{} here", access.label),
        );
        let mut previous_search = None;
        for &(holder, borrow, after) in conflicts {
            let noun = borrow.words.noun;
            error = error.label(
                owner,
                body.instructions.span(borrow.instruction),
                format!("{noun} made here"),
            );
            // Loans arrive in holder order at each point on this one path.
            let search = (holder, after.ids.len());
            if previous_search != Some(search) {
                error = self.label_later_use(error, holder, after);
                previous_search = Some(search);
            }
        }
        // How long a temporary lasts is not written in the code.
        if body.slots[slot].name.is_none() {
            let help = "a temporary lasts until its statement ends, \
                        or as long as the variable a `let` or `=` gives it to";
            error = error.help(help, Vec::new());
        }
        error
    }

    /// At a call, the first loan broken when the `waiting` loans, those
    /// reserved until it, take hold: a `&mut` borrow of each one's place,
    /// checked against every holder `live` just before the call (used after
    /// it, or an argument of it) other than those that carry the argument
    /// to it.
    pub(super) fn activation_error(
        &self,
        waiting: &[(Reservation, Id<mir::Instruction>)],
        held: &Held,
        live: &Bits<Holder>,
        reported: &mut Bits<Loan>,
        after: Path<'_>,
    ) -> Option<Diagnostic> {
        for &(reservation, instruction) in waiting {
            let borrowed = self.holders.borrowed(instruction);
            let [Some(mut access), None] = self.accesses(instruction) else {
                unreachable!("a borrow accesses its place")
            };
            access.reads = false; // it takes hold now
            let own = self.holders.value_holder(instruction);
            let skip = |holder, _| holder == own || Some(holder) == reservation.carrier;
            if let Some((holder, borrow)) = self
                .broken_loans(&access, held, live, &skip, reported)
                .next()
            {
                let error = self.loan_error(&access, &[(holder, borrow, after)]);
                let note = format!(
                    "a {} argument takes hold when the call starts",
                    borrowed.words.writable
                );
                return Some(error.note(note));
            }
        }
        None
    }
}
