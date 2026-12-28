//! The loan check: a place used in a way that a reference to it forbids
//! while that reference is still in use, or a variable whose scope ends
//! while a reference to it is still in use (T0037), a reference to a local
//! returned or stored through a parameter (T0036), one returned to a
//! parameter its `in` does not name (T0016), and stores it cannot follow
//! (T0043).
//!
//! A loan is one `Borrow`, or what a caller lent through a parameter
//! (below). A holder is a pointer that may hold loans: one of
//! a slot's `holders` (a reference, slice or interface in a variable or
//! temporary, on its own or in a field, however deep), or the value of an
//! instruction that gives a pointer. So each field of a struct keeps its own
//! loans. Liveness is by holder too: reading `p.second` uses only the holders
//! of `p.second`, so what `p.first` points at may change meanwhile, and a
//! whole use of `p` uses them all. A loan is in use after a point when some
//! holder that holds it is used again later, so a borrow lasts until the
//! last use of the reference, not to its block's end.
//!
//! Loans compare the steps from a slot, so even fields that share an
//! address stay distinct. Holders are found by their byte offsets in the
//! slot, up to the first pointer the place goes through.
//!
//! Two dataflow passes, then two walks, each over only the instructions
//! that can give, use or break a loan:
//!
//! 1. Backward: the holders used again later (liveness).
//! 2. Forward: the loans each holder may hold. A `Borrow` holds its own
//!    loan and, when it goes through a reference (`&mut r.*`), the loans of
//!    `r`, so what `r` refers to stays borrowed while the new reference is in
//!    use; borrowing a struct holds the loans of the holders in the place
//!    too, so what a reference to it reads out still counts them. Copying a
//!    reference copies its loans; a write to the bytes of exactly known
//!    holders replaces them and ends each loan of a place through them,
//!    which now names what the new reference points to. A write behind a
//!    reference adds its loans to the reference and to the places it
//!    borrowed; one behind a parameter's reference goes in the summary
//!    (`ParameterStore`), for the callers to add, unless it holds a loan of
//!    the function's own storage (T0036) or of what that reference points
//!    to (T0007); one whose reference may point where neither is, deeper
//!    than that, is refused (T0043): the loan would outlive what it borrows
//!    unseen.
//!    Each block passes on only the loans of holders live at its end, and
//!    of the holders of a variable one of those borrowed, which a pointer
//!    to it may read (`Holders::keep_used`): a
//!    loan is read only through a holder that is used, so no error can need
//!    another dead holder's, and what is carried follows the references in
//!    use, not every reference the function ever made.
//! 3. Each `return`: what it hands back may hold no loan of the function's
//!    own storage (T0036) and no parameter loan its `in` does not name
//!    (T0016); the rest is the summary's `result`.
//! 4. Each line: its accesses, checked against the loans of the holders in
//!    use after it, and its stores behind a pointer (`check_stores`).
//!
//! A shared loan forbids changing, moving, ending and `&mut` borrowing its
//! place; a `&mut` loan forbids every access. Places conflict when their
//! ranges meet at each level both reach (`p` and `p.x`, not `p.x` and
//! `p.y`). Changing a variable or ending its scope only touches its own
//! storage, so a loan reached through the reference stored there is not
//! broken.
//!
//! A `&mut` borrow used only as a call argument is reserved until the call
//! (two-phase): until then it acts as a shared loan, so the other arguments
//! may read the place (`update(&mut x, read(&x))`). When the call starts it
//! takes hold, and a reference to the place still in use then, the call's
//! other arguments included, is an error (`both(&mut x, &x)`). An argument
//! passed in memory is a temporary copy, so a borrow stored there and used
//! only by the call is reserved too.
//!
//! Each holder a call returns holds all the loans of the arguments its
//! function's origins name (`in`), so they stay borrowed while it is in use;
//! a `&mut` argument a call keeps past its end, in what it returns or
//! stores (`Holders::kept_holders`), is never reserved.
//! Each holder of a parameter holds two parameter loans, numbered after the
//! borrows, for what the caller lent (`ParameterLoan`): what it passed, and
//! what that points to holds; they conflict with nothing here. A returned
//! value may hold only the parameter loans of the parameters the origins
//! name, and no loan of the function's own storage (T0036). Which ones it
//! holds is the function's summary (`LoanSummary`), and a call of a function
//! with one needs only those of its arguments; one whose summary stores
//! through a parameter adds the stored loans to what the argument points to,
//! as a store there does. A result kept in memory is one holder, which each
//! write to it adds to.

mod errors;
mod holders;
mod passes;
mod places;
mod two_phase;

use std::ops::Range;
use std::sync;

use arena::Id;
use arena::graphs;
use diagnostics::Diagnostic;
use ids::DeclarationCopy;
use rustc_hash::FxHashMap;
use rustc_hash::FxHashSet;

use crate::Bits;
use crate::loans::holders::Held;
use crate::loans::holders::Holders;
use crate::loans::holders::Lent;
use crate::loans::two_phase::Reservation;

/// A pointer that may hold loans: each slot's holders in slot order, then
/// one for each `Borrow`, `Load` or `Call` giving a pointer, then one for a
/// result kept in memory, then, for each holder of a parameter, one for
/// what stores through it put where it points (`Holders::pointee_holder`).
/// Only named by `Id<Holder>`.
enum Holder {}

/// One `Borrow`, numbered from 0 in instruction order, then two parameter
/// loans for each holder of a parameter (`ParameterLoan`). Only named by
/// `Id<Loan>`.
enum Loan {}

/// The `holder`th reference, slice or interface of the parameter at
/// `position`, counting each in it in order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ParameterHolder {
    position: u32,
    holder: u32,
}

impl ParameterHolder {
    /// The parameter's slot: the one at its position.
    fn slot(self) -> Id<mir::Slot> {
        Id::from_index(self.position as usize)
    }
}

/// What a caller lends a function through one of its parameters: what it
/// passed in the parameter holder `of`, or, when `pointee`, only what that
/// one points to holds. A value read out of what a reference points to
/// needs only the second, so the reference itself may change meanwhile.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ParameterLoan {
    of: ParameterHolder,
    pointee: bool,
}

/// A store a function makes through a parameter: what the parameter holder
/// `into` points to may hold `loan` once it returns.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct ParameterStore {
    into: ParameterHolder,
    loan: ParameterLoan,
}

/// What a function does with the loans its callers pass, found from its
/// body, so a call needs no more of them than the body does.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct LoanSummary {
    /// The parameter loans its result may hold, in order. Its origins
    /// (`in`) name the parameters they may come from; for a body without
    /// errors this is narrower.
    result: Box<[ParameterLoan]>,
    /// The stores it makes through its parameters, in order.
    stores: Box<[ParameterStore]>,
}

/// A direct call can pass loans back through a mutable argument or
/// its return value. Method tables need the check for hidden stores.
pub fn dependencies(body: &mir::Body) -> impl Iterator<Item = DeclarationCopy> {
    body.named_calls()
        .filter_map(|(function, call)| match call {
            Some((signature, false)) if signature.origins.is_empty() => None,
            _ => Some(function),
        })
}

/// Loan results for one program. Only a function whose body can still
/// arrive delays a caller. Other calls use the origins in their signature.
#[derive(Default)]
pub struct Analysis {
    summaries: FxHashMap<DeclarationCopy, Option<LoanSummary>>,
    waiting: FxHashMap<DeclarationCopy, sync::Arc<mir::Body>>,
}

/// Before module end, a missing body can still arrive.
pub enum Scope<'a> {
    Reached(&'a FxHashSet<DeclarationCopy>),
    Ready,
    ModuleEnd,
}

impl Analysis {
    /// All bodies built so far have finished their borrow checks.
    pub fn is_settled(&self) -> bool {
        self.waiting.is_empty()
    }

    /// A body that has finished without MIR cannot produce a summary.
    pub fn unavailable(&mut self, function: DeclarationCopy) {
        self.summaries.insert(function, None);
    }

    /// A callee lost its tentative body. Recompute the caller's effects
    /// from the same MIR, in the ordinary group order.
    pub fn reconsider(&mut self, function: DeclarationCopy, body: &sync::Arc<mir::Body>) {
        self.summaries.remove(&function);
        self.waiting.insert(function, sync::Arc::clone(body));
    }

    /// Whether a caller still has to wait for this function's summary.
    pub fn pending(
        &self,
        function: DeclarationCopy,
        has_body: impl Fn(DeclarationCopy) -> bool,
    ) -> bool {
        !self.summaries.contains_key(&function) && has_body(function)
    }

    /// What a call can use now. A known empty summary is more precise
    /// than the signature alone.
    pub fn summary(&self, function: DeclarationCopy) -> Option<&LoanSummary> {
        self.summaries.get(&function).and_then(Option::as_ref)
    }

    /// Reuse the actual execution, including repeated blocks and skipped calls.
    pub fn check_path(
        &self,
        body: &mir::Body,
        path: crate::ConstantPath,
        pointer_bytes: u64,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let summary = |callee| self.summary(callee);
        if let Some(loans) = Loans::new(body, pointer_bytes, &summary, diagnostics) {
            let mut ids = Vec::new();
            for (index, &block) in path.blocks.iter().enumerate() {
                let lines = body.blocks[block].instructions;
                if index + 1 == path.blocks.len() && path.last_block_len < lines.len() {
                    ids.extend(body.lists.items(lines).take(path.last_block_len));
                } else {
                    ids.extend_from_slice(&loans.lines[block.index()]);
                }
            }
            loans.report_run(ids, path.exit, diagnostics);
        }
        diagnostics.extend(path.read_errors);
    }

    /// A reused body brings back its previous result, including the
    /// absence of MIR after an error.
    pub fn restore(&mut self, function: DeclarationCopy, previous: &Self) {
        if let Some(summary) = previous.summaries.get(&function) {
            self.summaries.insert(function, summary.clone());
        }
    }

    /// Check a function when its loan dependencies are ready, or keep its MIR
    /// for the module's remaining groups of mutually dependent bodies.
    pub fn check_function(
        &mut self,
        function: DeclarationCopy,
        body: &sync::Arc<mir::Body>,
        pointer_bytes: u64,
        has_body: impl Fn(DeclarationCopy) -> bool,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        if dependencies(body).any(|callee| self.pending(callee, &has_body)) {
            self.waiting.insert(function, sync::Arc::clone(body));
        } else {
            let summary = self.check_now(body, pointer_bytes, diagnostics);
            self.summaries.insert(function, Some(summary));
        }
    }

    /// Check one body with the available summaries. Without a summary
    /// a call uses the origins in its signature.
    pub fn check_now(
        &self,
        body: &mir::Body,
        pointer_bytes: u64,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> LoanSummary {
        let summary_of = |callee| self.summary(callee);
        let Some(loans) = Loans::new(body, pointer_bytes, &summary_of, diagnostics) else {
            return LoanSummary::default();
        };
        loans.report_graph(diagnostics)
    }

    /// Only complete groups can supply a final summary.
    pub fn settle(
        &mut self,
        pointer_bytes: u64,
        scope: Scope<'_>,
        has_body: impl Fn(DeclarationCopy) -> bool,
    ) -> Vec<(DeclarationCopy, Vec<Diagnostic>)> {
        let finished = matches!(scope, Scope::ModuleEnd);
        if self.is_settled() && !finished {
            return Vec::new();
        }
        let functions: Vec<_> = match scope {
            Scope::Reached(calls) if self.waiting.len() < calls.len() => self
                .waiting
                .keys()
                .copied()
                .filter(|call| calls.contains(call))
                .collect(),
            Scope::Reached(calls) => calls
                .iter()
                .copied()
                .filter(|call| self.waiting.contains_key(call))
                .collect(),
            Scope::Ready | Scope::ModuleEnd => self.waiting.keys().copied().collect(),
        };
        let index_of: FxHashMap<_, _> = functions
            .iter()
            .copied()
            .enumerate()
            .map(|(index, copy)| (copy, index))
            .collect();
        // A caller of an unfinished body must wait, even through a cycle.
        let mut blocked = vec![false; functions.len()];
        let mut edges = vec![Vec::new(); functions.len()];
        for (index, function) in functions.iter().enumerate() {
            for callee in dependencies(&self.waiting[function]) {
                if let Some(&to) = index_of.get(&callee) {
                    edges[index].push(to);
                } else if !finished && self.pending(callee, &has_body) {
                    blocked[index] = true;
                }
            }
        }
        let mut found = Vec::new();
        for group in graphs::groups(&edges) {
            if group
                .iter()
                .any(|&i| blocked[i] || edges[i].iter().any(|&to| blocked[to]))
            {
                for i in group {
                    blocked[i] = true;
                }
                continue;
            }
            let cyclic = group.len() > 1 || edges[group[0]].contains(&group[0]);
            let members = group.iter().map(|&i| functions[i]);
            self.check_group(members.clone(), cyclic, pointer_bytes, &mut found);
            if !finished {
                for function in members {
                    self.waiting.remove(&function);
                }
            }
        }
        if finished {
            self.waiting = FxHashMap::default();
        }
        found
    }

    /// Callees outside the group have settled. In a cycle, start empty
    /// and grow until stable. Only the last pass can report diagnostics.
    fn check_group(
        &mut self,
        members: impl Iterator<Item = DeclarationCopy> + Clone,
        cyclic: bool,
        pointer_bytes: u64,
        found: &mut Vec<(DeclarationCopy, Vec<Diagnostic>)>,
    ) {
        if cyclic {
            for function in members.clone() {
                self.summaries
                    .insert(function, Some(LoanSummary::default()));
            }
        }
        let start = found.len();
        loop {
            found.truncate(start);
            let mut changed = false;
            for function in members.clone() {
                let mut diagnostics = Vec::new();
                let mut summary =
                    self.check_now(&self.waiting[&function], pointer_bytes, &mut diagnostics);
                if !diagnostics.is_empty() {
                    found.push((function, diagnostics));
                }
                if cyclic {
                    let earlier = self
                        .summary(function)
                        .expect("a cycle starts with empty summaries");
                    if *earlier == summary {
                        continue;
                    }
                    summary = LoanSummary {
                        result: crate::sorted_union(&summary.result, &earlier.result, Ord::cmp)
                            .into(),
                        stores: crate::sorted_union(&summary.stores, &earlier.stores, Ord::cmp)
                            .into(),
                    };
                    changed |= *earlier != summary;
                }
                self.summaries.insert(function, Some(summary));
            }
            if !changed {
                break;
            }
        }
    }
}

fn holder_ids(range: Range<usize>) -> impl Iterator<Item = Id<Holder>> {
    range.map(Id::from_index)
}

/// The loan check of one function: its holders, and what the walks need
/// found from them first.
pub(super) struct Loans<'b> {
    holders: Holders<'b>,
    /// The call each borrow is reserved until, in borrow order.
    /// Empty when the body has no `&mut` borrows.
    reserved: Vec<Option<Reservation>>,
    /// By block, the lines that can give, use or break a loan, in order:
    /// what every walk walks (`lines_that_matter`).
    lines: Vec<Box<[Id<mir::Instruction>]>>,
}

/// One block of a function, or one execution of a constant. A failed
/// execution has no terminator, so no later use can follow its last line.
#[derive(Clone, Copy)]
struct Path<'a> {
    ids: &'a [Id<mir::Instruction>],
    end: Option<Id<mir::Block>>,
}

impl<'b> Loans<'b> {
    fn new(
        body: &'b mir::Body,
        pointer_bytes: u64,
        summary_of: &'b dyn Fn(DeclarationCopy) -> Option<&'b LoanSummary>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> Option<Self> {
        let mut borrows = Vec::new();
        let mut has_mutable_borrow = false;
        let mut stores = false;
        // A store may pass on a parameter's loan without a local borrow.
        for id in body.instructions.ids() {
            match &body.instructions[id].kind {
                mir::InstructionKind::Borrow { mutable, .. } => {
                    borrows.push(id);
                    has_mutable_borrow |= *mutable;
                }
                _ if stores => {}
                mir::InstructionKind::Call {
                    callee: mir::Callee::Function(function),
                    ..
                } => {
                    stores =
                        summary_of(*function).is_some_and(|summary| !summary.stores.is_empty());
                }
                kind => stores = passes::loan_stored_behind_pointer(kind, pointer_bytes).is_some(),
            }
        }
        errors::function_value_errors(body, summary_of, diagnostics);
        if borrows.is_empty() && body.returned.is_none() && !stores {
            return None;
        }
        let holders = Holders::new(body, pointer_bytes, summary_of, borrows);
        Some(Loans {
            reserved: if has_mutable_borrow {
                holders.reserved_loans()
            } else {
                Vec::new()
            },
            lines: holders.lines_that_matter(),
            holders,
        })
    }

    pub(super) fn constant(
        body: &'b mir::Body,
        pointer_bytes: u64,
        summary_of: &'b dyn Fn(DeclarationCopy) -> Option<&'b LoanSummary>,
        diagnostics: &mut Vec<Diagnostic>,
        watched: &mut Vec<bool>,
    ) -> Option<Self> {
        let loans = Self::new(body, pointer_bytes, summary_of, diagnostics)?;
        if crate::proven_safe(body, |errors| {
            loans.report_graph(errors);
        }) {
            return None;
        }
        watched.resize(body.instructions.len(), false);
        for &id in loans.lines.iter().flatten() {
            watched[id.index()] = true;
        }
        Some(loans)
    }

    fn report_graph(&self, diagnostics: &mut Vec<Diagnostic>) -> LoanSummary {
        let ends = self.live_at_ends();
        let starts = self.held_at_starts(&ends);
        let paths = self.lines.iter().enumerate().map(|(index, ids)| Path {
            ids,
            end: Some(Id::from_index(index)),
        });
        self.report(paths, starts, ends, diagnostics)
    }

    /// The entry expression takes no parameters and has one final return.
    pub(super) fn report_run(
        &self,
        mut ids: Vec<Id<mir::Instruction>>,
        exit: Option<mir::EntryExit>,
        diagnostics: &mut Vec<Diagnostic>,
    ) {
        let end = match exit {
            Some(mir::EntryExit::Returned(block)) => Some(block),
            Some(mir::EntryExit::Failed { block, position }) => {
                self.include_call_borrows(block, position, &mut ids);
                None
            }
            None => None,
        };
        let live = end
            .and_then(|block| self.holders.returned_holders(block))
            .map_or_else(Vec::new, |(holders, _)| holder_ids(holders).collect());
        self.report(
            std::iter::once(Path { ids: &ids, end }),
            vec![Some(Held::default())],
            vec![live],
            diagnostics,
        );
    }

    /// An unavailable address can stop the first borrow of a call.
    /// Its direct arguments must still be valid together. A check or a
    /// nested call could prevent the outer call, so never cross either.
    fn include_call_borrows(
        &self,
        block: Id<mir::Block>,
        position: usize,
        ids: &mut Vec<Id<mir::Instruction>>,
    ) {
        let body = self.holders.body;
        let lines = body.blocks[block].instructions;
        let stopped = body.lists.get(lines, position);
        let borrow = |id| {
            matches!(
                body.instructions[id].kind,
                mir::InstructionKind::Borrow { .. }
            )
        };
        if !borrow(stopped) || ids.last() != Some(&stopped) {
            return;
        }
        for next in body.lists.items(lines).skip(position + 1) {
            let kind = &body.instructions[next].kind;
            if matches!(kind, mir::InstructionKind::Check { .. }) {
                return;
            }
            let mir::InstructionKind::Call { arguments, .. } = kind else {
                continue;
            };
            let Some(first) = arguments
                .iter()
                .position(|&arg| arg == mir::Operand::Value(stopped))
            else {
                return;
            };
            for &arg in &arguments[first + 1..] {
                if let mir::Operand::Value(value) = arg
                    && borrow(value)
                {
                    ids.push(value);
                }
            }
            ids.push(next);
            return;
        }
    }

    fn report<'a>(
        &self,
        paths: impl Iterator<Item = Path<'a>> + Clone,
        starts: Vec<Option<Held>>,
        ends: Vec<Vec<Id<Holder>>>,
        diagnostics: &mut Vec<Diagnostic>,
    ) -> LoanSummary {
        let body = self.holders.body;
        let mut reported = Bits::new(self.holders.loan_count());
        let mut errors = Vec::new();
        let mut stores = Vec::new(); // the stores through parameters
        let (result, reported_returns) = self.report_returns(paths.clone(), &starts, &mut errors);
        // The reserved loans by the call they wait for, so each call finds
        // its own without a walk over every borrow; those of one call stay
        // in borrow order, so the first that conflicts is the one reported.
        let mut reservations: Vec<(Reservation, Id<mir::Instruction>)> = (self.reserved.iter())
            .zip(&self.holders.borrows)
            .filter_map(|(reservation, &borrow)| Some(((*reservation)?, borrow)))
            .collect();
        reservations.sort_by_key(|&(reservation, _)| reservation.call);
        let mut transfers = Vec::new();
        let mut conflicts = Vec::new();
        for ((path, start), end) in paths.zip(starts).zip(ends) {
            let Some(mut held) = start else {
                continue; // not reached
            };
            let ids = path.ids;
            // The holders used later: walked back to the block's start once,
            // keeping only the holders each instruction flips, so the walk
            // forward toggles them back in order. A set kept per instruction
            // would grow with the block's length times its holders.
            let mut live = self.holders.live_set(&end);
            let mut flips = Vec::new(); // (position, holder), the last first
            let walked = ids.iter().enumerate();
            for (position, &id) in walked.clone().rev() {
                // A constant can stop partway through a transfer. Only pair completed moves.
                if let mir::InstructionKind::Moved { first, place, .. } =
                    &body.instructions[id].kind
                {
                    transfers.push((*first, place));
                }
                self.holders
                    .step_live(&mut live, id, |holder| flips.push((position, holder)));
            }
            let mut moving = None;
            for (position, &id) in walked {
                if let Some(&(first, place)) = transfers.last()
                    && id == first
                {
                    moving = Some(place.as_place_ref());
                }
                let after = Path {
                    ids: &ids[position + 1..],
                    end: path.end,
                };
                // `live` is before `id` here, when a call's reserved arguments
                // take hold. A call's only access is the write of a result in
                // memory, to a new place no loan reaches (`lower_into`), so an
                // instruction has at most one of the two errors.
                let first = reservations.partition_point(|(waiting, _)| waiting.call < id);
                let end = reservations.partition_point(|(waiting, _)| waiting.call <= id);
                let waiting = &reservations[first..end];
                if let Some(error) =
                    self.activation_error(waiting, &held, &live, &mut reported, after)
                {
                    errors.push((body.instructions.span(id).start, error));
                }
                while let Some(&(at, holder)) = flips.last()
                    && at == position
                {
                    live.toggle(holder);
                    flips.pop();
                }
                let defined = self.holders.defines(id);
                for mut access in self.accesses(id).into_iter().flatten() {
                    // A copy can overwrite a pointer that carries a conflicting loan.
                    // Take the source before that write. Parts only move together at the end.
                    let source = moving.is_some() && matches!(access.kind, mir::AccessKind::Read);
                    if source && moving == Some(access.place) {
                        access.reads = false;
                    }
                    // A place ending under a returned reference is the return's one mistake.
                    let skip = |holder: Id<Holder>, loan| {
                        defined.contains(&holder.index())
                            || (matches!(access.kind, mir::AccessKind::End)
                                && reported_returns.has(loan))
                    };
                    let mut broken = self.broken_loans(&access, &held, &live, &skip, &mut reported);
                    if source || matches!(access.kind, mir::AccessKind::Move) {
                        // A loan can end between two parts. Keep its actual last use.
                        conflicts.extend(broken.map(|(holder, borrow)| (holder, borrow, after)));
                        if source {
                            continue;
                        }
                        if !conflicts.is_empty() {
                            let error = self.loan_error(&access, &conflicts);
                            errors.push((body.instructions.span(id).start, error));
                            conflicts.clear();
                        }
                        transfers.pop();
                        moving = None;
                    } else if let Some((holder, borrow)) = broken.next() {
                        let error = self.loan_error(&access, &[(holder, borrow, after)]);
                        errors.push((body.instructions.span(id).start, error));
                        break;
                    }
                }
                let indirect = self.holders.step_held(&mut held, id);
                self.check_stores(&indirect, id, &mut errors, &mut stores);
                self.holders.keep_used(&mut held, |holder| live.has(holder));
            }
        }
        errors.sort_by_key(|&(start, _)| start);
        diagnostics.extend(errors.into_iter().map(|(_, error)| error));
        stores.sort_unstable();
        stores.dedup();
        LoanSummary {
            result: result.into(),
            stores: stores.into(),
        }
    }

    fn report_returns<'a>(
        &self,
        paths: impl Iterator<Item = Path<'a>>,
        starts: &[Option<Held>],
        errors: &mut Vec<(u32, Diagnostic)>,
    ) -> (Vec<ParameterLoan>, Bits<Loan>) {
        let body = self.holders.body;
        let mut reported_returns = Bits::new(self.holders.loan_count());
        let mut result = Vec::new(); // the parameter loans returned
        // Every `return` first, so a local whose reference is returned is
        // reported as that, not also as gone at its end, whatever the order
        // of the blocks (`broken_loans`).
        if let Some(returned_words) = body.returned {
            for (path, start) in paths.zip(starts) {
                let (Some(held), Some((returned, span))) = (
                    start,
                    path.end
                        .and_then(|block| self.holders.returned_holders(block)),
                ) else {
                    continue;
                };
                let mut at_return = held.clone();
                for &id in path.ids {
                    self.holders.step_held(&mut at_return, id);
                }
                let loans = at_return.loans_of(returned);
                self.return_errors(returned_words, span, &loans, &mut reported_returns, errors);
                result.extend(
                    loans
                        .iter()
                        .filter_map(|&loan| match self.holders.lent(loan) {
                            Lent::Parameter(parameter) => Some(parameter),
                            Lent::Borrow(_) => None,
                        }),
                );
            }
        }
        result.sort_unstable();
        result.dedup();
        (result, reported_returns)
    }
}
