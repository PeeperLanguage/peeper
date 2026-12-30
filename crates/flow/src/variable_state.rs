//! The variable state check (T0039, T0034, T0035 and T0007): a variable used
//! where some path left it unset or moved all or part of it, a move from
//! borrowed or unknown storage, and a variable without `mut` assigned twice.

use std::cell::OnceCell;
use std::cmp::Ordering;
use std::collections::{BTreeSet, VecDeque};
use std::ops::Range;

use arena::Id;
use diagnostics::Diagnostic;
use diagnostics::fix::Confidence;
use diagnostics::fix::Fix;
use mir::{AccessKind, InstructionKind, PlaceRef, Root, Slot, Step};
use source::Span;

use crate::Bits;
use crate::dataflow;
use crate::places;
use crate::predecessors_from;
use crate::proven_safe;
use crate::slot_name;
use crate::sorted_union;

/// A slot the check follows, numbered from 0 in slot order. Only named by
/// `Id<Tracked>`.
enum Tracked {}

/// Reports each variable used where it may not be set yet or was moved, and
/// each variable without `mut` assigned where it may already be set, once per
/// variable. Only a `let` without a value is
/// unset at first, and only a move unsets a variable or takes a part of a
/// place. So only a slot with one of the two is tracked: any other is set
/// wherever it is in scope, and the checker refuses a second assignment to
/// one without `mut`. A function with neither is not walked.
///
/// A slot declared with a value is set from the start and again where its
/// storage ends (`Dead`), as the next pass of a loop declares it anew: its
/// value may be built in place, a part at a time, with no whole write.
///
/// Forward dataflow over the reachable blocks: `dataflow` finds the `Facts`
/// at each block's start; the loop walks each block again from them and
/// reports at each use and whole write.
pub fn report_variable_state_errors(body: &mir::Body, diagnostics: &mut Vec<Diagnostic>) {
    let first = diagnostics.len();
    if let Some((tracked, entry)) = tracked_slots(body, diagnostics) {
        report_paths(body, &tracked, entry, &OnceCell::new(), diagnostics);
    }
    diagnostics[first..].sort_by_key(|error| error.labels[0].at.span.start);
}

fn report_paths(
    body: &mir::Body,
    tracked: &[Option<Id<Tracked>>],
    entry: Facts,
    paths: &OnceCell<MovePaths>,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let instructions = |block: Id<mir::Block>| body.lists.items(body.blocks[block].instructions);
    let starts = dataflow(
        body.blocks.len(),
        [(Id::from_index(0), entry)],
        |block| body.blocks[block].terminator.targets(),
        |block, facts| {
            for instruction in instructions(block) {
                facts.step(body, instruction, tracked);
            }
        },
        |a, b| a.join(b, body),
    );
    let mut reported = vec![false; body.slots.len()];
    for (block, start) in body.blocks.ids().zip(starts) {
        let Some(mut facts) = start else {
            continue;
        };
        for (position, instruction) in instructions(block).enumerate() {
            facts.check(
                body,
                instruction,
                tracked,
                &mut reported,
                move |slot, parts| move_sites(body, slot, parts, block, position, paths),
                diagnostics,
            );
        }
    }
}

/// The entry expression has one path. Only moves it actually executes count.
pub(super) fn constant<'a>(
    body: &'a mir::Body,
    diagnostics: &mut Vec<Diagnostic>,
    watched: &mut Vec<bool>,
) -> Option<impl FnMut(Id<mir::Instruction>, &mut Vec<Diagnostic>) -> bool + use<'a>> {
    let (tracked, mut facts) = tracked_slots(body, diagnostics)?;
    let paths = OnceCell::new();
    if proven_safe(body, |errors| {
        report_paths(body, &tracked, facts.clone(), &paths, errors);
    }) {
        return None;
    }
    // A loop can execute many instructions between two uses of a tracked slot.
    watched.resize(body.instructions.len(), false);
    for id in body.instructions.ids() {
        body.instructions[id].kind.accesses(|access| {
            if let Root::Slot(slot) = access.place.root
                && tracked[slot.index()].is_some()
            {
                watched[id.index()] = true;
            }
        });
    }
    let mut reported = vec![false; tracked.len()];
    let mut moved = vec![None; tracked.len()];
    Some(move |id, errors: &mut Vec<Diagnostic>| {
        let before = errors.len();
        facts.check(
            body,
            id,
            &tracked,
            &mut reported,
            |slot, parts| {
                // Locate the failed use only on error. The run needs no trace.
                let (block, position) = body
                    .blocks
                    .ids()
                    .find_map(|block| {
                        let mut lines = body.lists.items(body.blocks[block].instructions);
                        Some((block, lines.position(|line| line == id)?))
                    })
                    .expect("the interpreter visits an instruction in the entry body");
                // On one execution a part can be missing only if the whole is present.
                let whole = moved[slot.index()].filter(|_| parts.is_empty());
                let mut sites = move_sites(body, slot, parts, block, position, &paths);
                sites.retain(|&(site, _)| {
                    Some(site) == whole || !moved_place(body, site).1.is_empty()
                });
                sites
            },
            errors,
        );
        if let InstructionKind::Moved { place, .. } = &body.instructions[id].kind
            && let Some(slot) = place.as_place_ref().whole_slot()
        {
            moved[slot.index()] = Some(id);
        }
        errors.len() == before
    })
}

/// Keep independent unset operands of the same calculation together.
/// No operand past a call, write or branch is known to be reached.
pub(super) fn check_other_reads(
    body: &mir::Body,
    block: Id<mir::Block>,
    position: usize,
    check: &mut dyn FnMut(Id<mir::Instruction>, &mut Vec<Diagnostic>) -> bool,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let reads = |id| {
        matches!(
            body.instructions[id].kind,
            InstructionKind::Read { .. } | InstructionKind::Load { .. }
        )
    };
    let lines = body.blocks[block].instructions;
    let operands = body
        .lists
        .items(lines)
        .skip(position)
        .take_while(|&id| reads(id));
    for id in operands.skip(1) {
        check(id, diagnostics);
    }
}

/// A move must name owned storage exactly, even in a constant.
fn tracked_slots(
    body: &mir::Body,
    diagnostics: &mut Vec<Diagnostic>,
) -> Option<(Vec<Option<Id<Tracked>>>, Facts)> {
    let starts_set = |slot| body.slots[slot].initialized;
    let moves = |id| matches!(body.instructions[id].kind, InstructionKind::Moved { .. });
    let mut needs_tracking = !body.slots.ids().all(starts_set);
    if !needs_tracking && !body.instructions.ids().any(moves) {
        return None;
    }
    let mut moved = vec![None; body.slots.len()];
    let mut reachable = None;
    for block in body.blocks.ids() {
        // One move followed only by disjoint accesses needs no dataflow.
        // A second move needs the full set, even if the two are disjoint.
        needs_tracking |= body.blocks[block].terminator.targets().next().is_some();
        for id in body.lists.items(body.blocks[block].instructions) {
            let kind = &body.instructions[id].kind;
            if !needs_tracking {
                kind.accesses(|access| {
                    if let Root::Slot(slot) = access.place.root
                        && !matches!(access.kind, AccessKind::End)
                        && let Some(site) = moved[slot.index()]
                    {
                        let (_, missing) = moved_place(body, site);
                        needs_tracking |= matches!(access.kind, AccessKind::Move)
                            || missing.is_empty()
                            || places::overlap(access.place.steps, missing).is_some();
                    }
                });
            }
            let InstructionKind::Moved {
                place, lent_again, ..
            } = kind
            else {
                continue;
            };
            let place = place.as_place_ref();
            if let Root::Slot(slot) = place.root
                && can_move_parts(place.steps)
            {
                moved[slot.index()] = Some(id);
            } else if reachable.get_or_insert_with(|| body.reachable())[block.index()] {
                diagnostics.push(partial_move(
                    body,
                    body.instructions.span(id),
                    place,
                    *lent_again,
                ));
            }
        }
    }
    if !needs_tracking {
        return None;
    }
    let mut count = 0;
    let tracked: Vec<_> = (body.slots.ids())
        .map(|slot| {
            let follows = !body.slots[slot].initialized || moved[slot.index()].is_some();
            follows.then(|| {
                count += 1;
                Id::from_index(count - 1)
            })
        })
        .collect();
    let mut entry = Facts::new(count);
    for slot in body.slots.ids().filter(|&slot| starts_set(slot)) {
        if let Some(followed) = tracked[slot.index()] {
            entry.declare(followed, true);
        }
    }
    Some((tracked, entry))
}

/// Initialization belongs to the slot. A move can leave just one part missing.
#[derive(Clone, PartialEq)]
struct Facts {
    always: Bits<Tracked>, // set on every path to here, even if moved since ("and")
    maybe: Bits<Tracked>,  // set on some path to here, even if moved since ("or")
    moved: Bits<Tracked>,  // whole slot moved on some path and not since replaced
    parts: Vec<Id<mir::Instruction>>, // missing parts, ordered by place then move site
}

/// Built on the first move error that needs another block. The proof
/// and the run of a constant share the same graph.
struct MovePaths {
    incoming: Vec<Vec<Id<mir::Block>>>,
    postorder: Vec<usize>,
}

impl Facts {
    /// Nothing set or moved, for `count` tracked slots.
    fn new(count: usize) -> Facts {
        let none = Bits::new(count);
        Facts {
            always: none.clone(),
            maybe: none.clone(),
            moved: none,
            parts: Vec::new(),
        }
    }

    /// `followed` where it is declared: set when declared with a value, else
    /// unset. A new value clears the whole move.
    fn declare(&mut self, followed: Id<Tracked>, set: bool) {
        if set {
            self.always.set(followed);
            self.maybe.set(followed);
        } else {
            self.always.clear(followed);
            self.maybe.clear(followed);
        }
        self.moved.clear(followed);
    }

    /// Check before applying writes. A copy reads one place and writes another.
    fn check(
        &mut self,
        body: &mir::Body,
        id: Id<mir::Instruction>,
        tracked: &[Option<Id<Tracked>>],
        reported: &mut [bool],
        moves: impl Fn(Id<Slot>, Vec<Id<mir::Instruction>>) -> Vec<(Id<mir::Instruction>, bool)>,
        errors: &mut Vec<Diagnostic>,
    ) {
        let span = body.instructions.span(id);
        let kind = &body.instructions[id].kind;
        kind.accesses(|access| {
            let writes = match access.kind {
                AccessKind::Write => true,
                AccessKind::Locate
                | AccessKind::Read
                | AccessKind::Borrow { .. }
                | AccessKind::Address => false,
                AccessKind::Move => return, // the read before it is the use
                AccessKind::End => return,
            };
            let Root::Slot(slot) = access.place.root else {
                return;
            };
            let Some(followed) = tracked[slot.index()] else {
                return;
            };
            if reported[slot.index()] {
                return;
            }
            let error = if writes && access.place.whole_slot().is_some() {
                // A slot declared with a value: the checker refuses a
                // second assignment to one without `mut`.
                let declared = &body.slots[slot];
                let assigned =
                    self.maybe.has(followed) && !declared.mutable && !declared.initialized;
                assigned.then(|| {
                    let set = if self.always.has(followed) {
                        "is already set here"
                    } else {
                        "may already be set here"
                    };
                    second_assignment(body, slot, span, set)
                })
            } else {
                let mut parts = self.blocking_parts(body, slot, &access);
                let moved = self.moved.has(followed) || !parts.is_empty();
                if !moved && self.always.has(followed) {
                    return;
                }
                let written = (writes && !access.place.is_behind_pointer())
                    .then(|| part_and_holder(access.place.steps.last())[0]);
                Some(if moved {
                    parts.sort_unstable();
                    moved_use(body, slot, span, moves(slot, parts), written)
                } else {
                    let state = if self.maybe.has(followed) {
                        "is not set on every path to here"
                    } else {
                        "is not set yet here"
                    };
                    unset_use(body, slot, span, state, written)
                })
            };
            if let Some(error) = error {
                reported[slot.index()] = true;
                errors.push(error);
            }
        });
        self.step(body, id, tracked);
    }

    /// A write needs its parent. Locating a place needs only the root
    /// and any pointer read to reach it, even in an empty pattern.
    fn blocking_parts(
        &self,
        body: &mir::Body,
        slot: Id<Slot>,
        access: &mir::PlaceAccess<'_>,
    ) -> Vec<Id<mir::Instruction>> {
        if self.parts.is_empty()
            || matches!(access.kind, AccessKind::Locate) && !access.place.is_behind_pointer()
        {
            return Vec::new();
        }
        let steps = access.place.steps;
        let candidates = self.candidates(body, slot, steps);
        self.parts[candidates]
            .iter()
            .copied()
            .filter(|&site| {
                let (owner, missing) = moved_place(body, site);
                owner == slot
                    && (!matches!(access.kind, AccessKind::Write) || missing.len() < steps.len())
                    && places::overlap(steps, missing).is_some()
            })
            .collect()
    }

    /// Skip unrelated slots and siblings in large sets. Stop at a possible
    /// ancestor or a runtime index and let the overlap check decide.
    fn candidates(&self, body: &mir::Body, slot: Id<Slot>, steps: &[Step]) -> Range<usize> {
        if self.parts.len() < 8 {
            return 0..self.parts.len();
        }
        let mut start = self
            .parts
            .partition_point(|&site| moved_place(body, site).0 < slot);
        let mut end = self
            .parts
            .partition_point(|&site| moved_place(body, site).0 <= slot);
        for (depth, key) in steps.iter().map_while(part_number).enumerate() {
            let number = |site| moved_place(body, site).1.get(depth).and_then(part_number);
            if start == end || number(self.parts[start]).is_none() {
                break;
            }
            start += self.parts[start..end].partition_point(|&site| number(site) < Some(key));
            end = start + self.parts[start..end].partition_point(|&site| number(site) == Some(key));
        }
        start..end
    }

    fn step(
        &mut self,
        body: &mir::Body,
        id: Id<mir::Instruction>,
        tracked: &[Option<Id<Tracked>>],
    ) {
        body.instructions[id].kind.accesses(|access| {
            let Root::Slot(slot) = access.place.root else {
                return;
            };
            let Some(followed) = tracked[slot.index()] else {
                return;
            };
            let steps = access.place.steps;
            match access.kind {
                AccessKind::Write | AccessKind::End => {
                    if steps.is_empty() {
                        self.declare(
                            followed,
                            matches!(access.kind, AccessKind::Write)
                                || body.slots[slot].initialized,
                        );
                    }
                    // A runtime index may hit a missing element but cannot prove it did.
                    if !self.parts.is_empty() {
                        let candidates = self.candidates(body, slot, steps);
                        self.parts
                            .extract_if(candidates, |&mut site| replaces(body, access.place, site))
                            .for_each(drop);
                    }
                }
                AccessKind::Move => {
                    if steps.is_empty() {
                        self.moved.set(followed);
                    } else if can_move_parts(steps)
                        && let Err(at) = self
                            .parts
                            .binary_search_by(|&other| move_order(body, other, id))
                    {
                        self.parts.insert(at, id);
                    }
                }
                AccessKind::Locate
                | AccessKind::Read
                | AccessKind::Borrow { .. }
                | AccessKind::Address => {}
            }
        });
    }

    /// Every outstanding move on either incoming path can affect a later use.
    fn join(&self, other: &Facts, body: &mir::Body) -> Facts {
        Facts {
            always: self.always.combine(&other.always, |a, b| a & b),
            maybe: self.maybe.combine(&other.maybe, |a, b| a | b),
            moved: self.moved.combine(&other.moved, |a, b| a | b),
            parts: sorted_union(&self.parts, &other.parts, |&a, &b| move_order(body, a, b)),
        }
    }
}

fn moved_place(body: &mir::Body, site: Id<mir::Instruction>) -> (Id<Slot>, &[Step]) {
    let InstructionKind::Moved { place, .. } = &body.instructions[site].kind else {
        unreachable!("only moves have an outstanding site")
    };
    let Root::Slot(slot) = place.root else {
        unreachable!("only owned places can move")
    };
    (slot, &place.steps)
}

/// A write restores its own place and everything below it, on this path.
fn replaces(body: &mir::Body, write: PlaceRef, site: Id<mir::Instruction>) -> bool {
    let (slot, missing) = moved_place(body, site);
    write.root == Root::Slot(slot) && missing.starts_with(write.steps)
}

fn can_move_parts(steps: &[Step]) -> bool {
    steps.iter().all(|step| part_number(step).is_some())
}

/// Only these steps select one owned part, including a zero-sized one.
fn part_number(step: &Step) -> Option<u64> {
    match *step {
        Step::Field { index, .. } => Some(index),
        Step::Index {
            index: mir::Operand::Constant { bits, .. },
            count: Some(_),
            ..
        } => Some(bits[0]),
        Step::Offset(_) | Step::Index { .. } | Step::From { .. } | Step::Through { .. } => None,
    }
}

fn move_order(body: &mir::Body, a: Id<mir::Instruction>, b: Id<mir::Instruction>) -> Ordering {
    let (left, x) = moved_place(body, a);
    let (right, y) = moved_place(body, b);
    left.cmp(&right)
        .then_with(|| x.iter().map(part_number).cmp(y.iter().map(part_number)))
        .then(a.cmp(&b))
}

impl MovePaths {
    /// In depth-first order a block finishes after its successors, except
    /// for jumps back to an active loop header.
    fn new(body: &mir::Body) -> Self {
        let mut order = vec![0; body.blocks.len()];
        let mut pending = vec![(Id::from_index(0), false)];
        let mut next = 1;
        while let Some((block, leaving)) = pending.pop() {
            if leaving {
                order[block.index()] = next;
                next += 1;
            } else if order[block.index()] == 0 {
                order[block.index()] = usize::MAX;
                pending.push((block, true));
                let targets = body.blocks[block].terminator.targets();
                pending.extend(targets.map(|to| (to, false)));
            }
        }
        let reached = body.blocks.ids().filter(|block| order[block.index()] != 0);
        Self {
            incoming: predecessors_from(body, reached),
            postorder: order,
        }
    }
}

/// Find the last moves before the use, stopping at whole writes and storage ends.
/// Search this pass first so a detour through a loop cannot mislabel a move.
fn move_sites(
    body: &mir::Body,
    slot: Id<Slot>,
    parts: Vec<Id<mir::Instruction>>,
    block: Id<mir::Block>,
    position: usize,
    paths: &OnceCell<MovePaths>,
) -> Vec<(Id<mir::Instruction>, bool)> {
    let use_site = body.lists.get(body.blocks[block].instructions, position);
    let used = body.instructions.span(use_site);
    let mut traced = BTreeSet::new();
    let mut sites = Vec::new();
    let mut pending = VecDeque::from([(block, position, false, parts)]);
    while let Some((block, end, earlier, mut parts)) = pending.pop_front() {
        let instructions = body.blocks[block].instructions;
        // Paths can repair different parts. Revisit a block only for
        // moves we have not already traced through it on another path.
        if end == instructions.len() {
            parts.retain(|&site| traced.insert((block, Some(site))));
            if !traced.insert((block, None)) && parts.is_empty() {
                continue;
            }
        }
        // A partial move leaves other parts live. Only a whole move,
        // a whole write or the storage end can stop this search.
        let last = (0..end).rev().find_map(|index| {
            let instruction = body.lists.get(instructions, index);
            if parts.binary_search(&instruction).is_ok() {
                sites.push((instruction, earlier));
                return None;
            }
            let mut last = None;
            body.instructions[instruction].kind.accesses(|access| {
                if access.place.whole_slot() != Some(slot) {
                    if matches!(access.kind, AccessKind::Write) {
                        parts.retain(|&site| !replaces(body, access.place, site));
                    }
                    return;
                }
                match access.kind {
                    AccessKind::Move => last = Some(Some((instruction, earlier))),
                    AccessKind::Write | AccessKind::End => last = Some(None),
                    AccessKind::Locate
                    | AccessKind::Read
                    | AccessKind::Borrow { .. }
                    | AccessKind::Address => {}
                }
            });
            last
        });
        if let Some(site) = last {
            sites.extend(site);
            continue;
        }
        let paths = paths.get_or_init(|| MovePaths::new(body));
        // A jump back can also take the final test and exit. The header
        // spans the loop, so only uses inside it belong to another pass.
        let scope = body.blocks.span(block);
        for &from in &paths.incoming[block.index()] {
            let full = body.blocks[from].instructions.len();
            if paths.postorder[from.index()] <= paths.postorder[block.index()]
                && scope.start <= used.start
                && used.end <= scope.end
            {
                pending.push_back((from, full, true, parts.clone()));
            } else {
                pending.push_front((from, full, earlier, parts.clone()));
            }
        }
    }
    sites
}

/// The name of `slot`, a variable the program declares: a slot made for a
/// value is set where it is made and read once, so it is never unset, moved
/// before a use or assigned twice.
fn written_name(body: &mir::Body, slot: Id<Slot>) -> &str {
    (body.slots[slot].name.as_deref()).expect("a variable-state error names a declared variable")
}

/// The error for `slot`, used at `span` where it is not set on every path to
/// there, as `state` says. A use that sets a `written` part, such as "a
/// field", needs the whole value set.
fn unset_use(
    body: &mir::Body,
    slot: Id<Slot>,
    span: Span,
    state: &str,
    written: Option<&str>,
) -> Diagnostic {
    let owner = body.declaration;
    let declared = body.slots.span(slot);
    let name = written_name(body, slot);
    let message = match written {
        Some(part) => format!("cannot set {part} of `{name}` before `{name}` is set"),
        None => format!("`{name}` is used before it is set"),
    };
    Diagnostic::new(diagnostics::USED_BEFORE_SET, message)
        .label(owner, span, format!("`{name}` {state}"))
        .label(owner, declared, "declared here without a value")
        .help(format!(
            "set `{name}` on every path before this use, or give it a value where it is declared"
        ))
}

/// The error for `slot`, used at `span` where some path moved it at one of
/// `moves`; a use that sets a `written` part, such as "a field".
fn moved_use(
    body: &mir::Body,
    slot: Id<Slot>,
    span: Span,
    mut moves: Vec<(Id<mir::Instruction>, bool)>,
    written: Option<&str>,
) -> Diagnostic {
    let owner = body.declaration;
    let name = slot_name(body, slot);
    let whole = moves
        .iter()
        .any(|&(site, _)| moved_place(body, site).1.is_empty());
    let message = match (written, whole) {
        (Some(part), true) => format!("cannot set {part} of {name} after {name} was moved"),
        (Some(part), false) => format!("cannot set {part} of {name} after part of it was moved"),
        (None, true) => format!("{name} is used after it was moved"),
        (None, false) => format!("{name} is used after part of it was moved"),
    };
    let mut error = Diagnostic::new(diagnostics::USED_AFTER_MOVE, message).label(
        owner,
        span,
        format!("{name} is used here"),
    );
    moves.sort_by_key(|&(site, earlier)| (body.instructions.span(site).start, earlier));
    moves.dedup_by_key(|(site, _)| body.instructions.span(*site));
    let previous_pass = moves.iter().any(|&(_, earlier)| earlier);
    for (site, _) in moves {
        let moved = body.instructions.span(site);
        let part = if moved_place(body, site).1.is_empty() {
            ""
        } else {
            "part of "
        };
        error = error.label(owner, moved, format!("{part}{name} is moved here"));
    }
    if previous_pass {
        error = error.note("it was moved in an earlier pass of the loop");
    }
    error
        .note("a value moves when used by value, unless its type copies")
        .help(format!(
            "set {name} again before this use, or stop moving it"
        ))
}

/// A reference cannot give up its target, and a runtime index cannot
/// name the element that a later assignment would have to replace.
fn partial_move(
    body: &mir::Body,
    span: Span,
    place: PlaceRef,
    lent_again: Option<&str>,
) -> Diagnostic {
    let owner = body.declaration;
    let (message, help) = if place.is_behind_pointer() {
        (
            "cannot move out of a reference or pointer".to_string(),
            "borrow it instead, or read only parts that copy".to_string(),
        )
    } else {
        let blocked = place.steps.iter().find(|step| part_number(step).is_none());
        let [part, whole] = part_and_holder(blocked);
        (
            format!("cannot move {part} out of its {whole}"),
            format!("move the whole {whole}, or read only parts that copy"),
        )
    };
    let error = Diagnostic::new(diagnostics::PARTIAL_MOVE, message).label(
        owner,
        span,
        "this value's type moves",
    );
    let Some(step) = lent_again else {
        return error.help(help);
    };
    let lend = |reference: &str| {
        vec![
            Fix::insert(owner, span.start, reference),
            Fix::insert(owner, span.end, step),
        ]
    };
    error
        .fix(
            "lend it again with `&mut`",
            lend("&mut "),
            Confidence::Manual,
        )
        .fix("or with `&`, to only read", lend("&"), Confidence::Manual)
}

/// Tuple elements are fields in MIR.
fn part_and_holder(step: Option<&Step>) -> [&'static str; 2] {
    match step {
        Some(Step::Index { .. }) => ["an element", "array"],
        _ => ["a field", "struct or tuple"],
    }
}

/// The error for `slot`, without `mut`, assigned at `span` where some path
/// already set it, as `set` says.
fn second_assignment(body: &mir::Body, slot: Id<Slot>, span: Span, set: &str) -> Diagnostic {
    let owner = body.declaration;
    let declared = body.slots.span(slot);
    let name = written_name(body, slot);
    Diagnostic::new(
        diagnostics::INVALID_ASSIGNMENT,
        format!("cannot assign twice to immutable `{name}`"),
    )
    .label(owner, span, format!("`{name}` {set}"))
    .immutable_binding(owner, declared, name, None)
}
