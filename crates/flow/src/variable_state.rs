//! The variable state check (T0039, T0034, T0035 and T0007): a variable used
//! where some path left it unset or moved it, a move out of a field or
//! element, and a variable without `mut` assigned where some path already
//! set it.

use std::cell::OnceCell;
use std::collections::VecDeque;

use arena::Id;
use diagnostics::Diagnostic;
use diagnostics::fix;
use mir::AccessKind;
use mir::InstructionKind;
use mir::PlaceRef;
use mir::Root;
use mir::Slot;
use mir::Step;
use source::Origin;
use source::Span;

use crate::Bits;
use crate::dataflow;
use crate::predecessors_from;

/// A slot the check follows, numbered from 0 in slot order. Only named by
/// `Id<Tracked>`.
enum Tracked {}

/// Reports each variable used where it may not be set yet or was moved, and
/// each variable without `mut` assigned where it may already be set, once per
/// variable; and each move out of a field. Only a `let` without a value is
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
                facts.step(body, &body.instructions[instruction].kind, tracked);
            }
        },
        Facts::join,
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
                move |slot| move_sites(body, slot, block, position, paths),
                diagnostics,
            );
        }
    }
}

/// The entry expression has one path. Remember only the last move of each
/// slot, so a repeated instruction can point to its previous execution.
pub(super) fn constant<'a>(
    body: &'a mir::Body,
    diagnostics: &mut Vec<Diagnostic>,
    watched: &mut Vec<bool>,
) -> Option<impl FnMut(Id<mir::Instruction>, &mut Vec<Diagnostic>) -> bool + use<'a>> {
    let (tracked, mut facts) = tracked_slots(body, diagnostics)?;
    let paths = OnceCell::new();
    if crate::proven_safe(body, |errors| {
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
            |slot| {
                // Locate the failed use only on error. The run needs no trace.
                let (block, position) = body
                    .blocks
                    .ids()
                    .find_map(|block| {
                        let mut lines = body.lists.items(body.blocks[block].instructions);
                        Some((block, lines.position(|line| line == id)?))
                    })
                    .expect("the interpreter visits an instruction in the entry body");
                let mut sites = move_sites(body, slot, block, position, &paths);
                sites.retain(|&(site, _)| Some(site) == moved[slot.index()]);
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

/// Only unset declarations and moved slots need tracking. Moving part
/// of a place is illegal on any reachable path, even in a constant.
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
    let mut moved = vec![false; body.slots.len()];
    let mut reachable = None;
    for block in body.blocks.ids() {
        // In straight-line code a move at the last use cannot cause an error.
        needs_tracking |= body.blocks[block].terminator.targets().next().is_some();
        for id in body.lists.items(body.blocks[block].instructions) {
            let kind = &body.instructions[id].kind;
            if !needs_tracking {
                kind.accesses(|access| {
                    if let Root::Slot(slot) = access.place.root
                        && !matches!(access.kind, AccessKind::End)
                    {
                        needs_tracking |= moved[slot.index()];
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
            if let Some(slot) = place.whole_slot() {
                moved[slot.index()] = true;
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
            let follows = !body.slots[slot].initialized || moved[slot.index()];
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

/// What is known about each tracked slot at one point of a function, one bit
/// per tracked slot in each set.
#[derive(Clone, PartialEq)]
struct Facts {
    always: Bits<Tracked>, // set on every path to here, even if moved since ("and")
    maybe: Bits<Tracked>,  // set on some path to here, even if moved since ("or")
    moved: Bits<Tracked>,  // moved on some path to here, not set or declared anew since ("or")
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
        }
    }

    /// `followed` where it is declared: set when declared with a value, else
    /// unset; never moved.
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
        moves: impl Fn(Id<Slot>) -> Vec<(Id<mir::Instruction>, bool)>,
        errors: &mut Vec<Diagnostic>,
    ) {
        let span = body.instructions.span(id);
        let kind = &body.instructions[id].kind;
        kind.accesses(|access| {
            let writes = match access.kind {
                AccessKind::Write => true,
                AccessKind::Read | AccessKind::Borrow { .. } | AccessKind::Address => false,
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
            } else if !self.always.has(followed) || self.moved.has(followed) {
                // Writing through a reference only reads the variable.
                let writes_part = writes && !access.place.is_behind_pointer();
                let written = writes_part.then(|| part_and_holder(access.place)[0]);
                Some(if self.moved.has(followed) {
                    moved_use(body, slot, span, moves(slot), written)
                } else {
                    let state = if self.maybe.has(followed) {
                        "is not set on every path to here"
                    } else {
                        "is not set yet here"
                    };
                    unset_use(body, slot, span, state, written)
                })
            } else {
                None
            };
            if let Some(error) = error {
                reported[slot.index()] = true;
                errors.push(error);
            }
        });
        self.step(body, kind, tracked);
    }

    /// The facts after `kind` runs in `body`, `tracked` giving each slot's
    /// number if it is tracked: a whole write sets it, a `Moved` of all of it
    /// marks it moved, and the end of its storage declares it anew for the
    /// next pass of a loop.
    fn step(&mut self, body: &mir::Body, kind: &InstructionKind, tracked: &[Option<Id<Tracked>>]) {
        kind.accesses(|access| {
            let Some(slot) = access.place.whole_slot() else {
                return;
            };
            let Some(followed) = tracked[slot.index()] else {
                return;
            };
            match access.kind {
                AccessKind::Write => self.declare(followed, true),
                AccessKind::Move => self.moved.set(followed),
                AccessKind::End => self.declare(followed, body.slots[slot].initialized),
                AccessKind::Read | AccessKind::Borrow { .. } | AccessKind::Address => {}
            }
        });
    }

    /// The facts where paths with `self` and `other` meet.
    fn join(&self, other: &Facts) -> Facts {
        Facts {
            always: self.always.combine(&other.always, |a, b| a & b),
            maybe: self.maybe.combine(&other.maybe, |a, b| a | b),
            moved: self.moved.combine(&other.moved, |a, b| a | b),
        }
    }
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
    block: Id<mir::Block>,
    position: usize,
    paths: &OnceCell<MovePaths>,
) -> Vec<(Id<mir::Instruction>, bool)> {
    let use_site = body.lists.get(body.blocks[block].instructions, position);
    let used = body.instructions.span(use_site);
    let mut seen = vec![false; body.blocks.len()];
    let mut sites = Vec::new();
    let mut pending = VecDeque::from([(block, position, false)]);
    while let Some((block, end, earlier)) = pending.pop_front() {
        let instructions = body.blocks[block].instructions;
        // The initial prefix leaves the full block available on a loop back.
        if end == instructions.len() && std::mem::replace(&mut seen[block.index()], true) {
            continue;
        }
        // The last move, whole write or end of `slot` before `end`: the move
        // is a site; the others end the path.
        let last = (0..end).rev().find_map(|index| {
            let instruction = body.lists.get(instructions, index);
            let mut last = None;
            body.instructions[instruction].kind.accesses(|access| {
                if access.place.whole_slot() != Some(slot) {
                    return;
                }
                match access.kind {
                    AccessKind::Move => last = Some(Some((instruction, earlier))),
                    AccessKind::Write | AccessKind::End => last = Some(None),
                    AccessKind::Read | AccessKind::Borrow { .. } | AccessKind::Address => {}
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
                pending.push_back((from, full, true));
            } else {
                pending.push_front((from, full, earlier));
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
        .help(
            format!(
                "set `{name}` on every path before this use, or give it a value where it is declared"
            ),
            Vec::new(),
        )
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
    let name = written_name(body, slot);
    let message = match written {
        Some(part) => format!("cannot set {part} of `{name}` after `{name}` was moved"),
        None => format!("`{name}` is used after it was moved"),
    };
    let mut error = Diagnostic::new(diagnostics::USED_AFTER_MOVE, message).label(
        owner,
        span,
        format!("`{name}` is used here"),
    );
    let previous_pass = moves.iter().any(|&(_, earlier)| earlier);
    moves.sort_by_key(|&(site, _)| body.instructions.span(site).start);
    moves.dedup_by_key(|(site, _)| body.instructions.span(*site));
    for (site, _) in moves {
        let moved = body.instructions.span(site);
        error = error.label(owner, moved, format!("`{name}` is moved here"));
    }
    if previous_pass {
        error = error.note("it was moved in an earlier pass of the loop");
    }
    error
        .note("a value moves when used by value, unless its type copies")
        .help(
            format!("set `{name}` again before this use, or stop moving it"),
            Vec::new(),
        )
}

/// The error for a value that moves, read by value at `span` from `place`, a
/// part of its slot: a value cannot be moved out of its struct, tuple or
/// array, nor out of what a reference or raw pointer points to. A `&mut` or
/// `&mut []` there can be lent again instead, with `lent_again` after it:
/// two guesses whose fixes write `&mut` or `&` before the place and the
/// step after it.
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
        let [part, whole] = part_and_holder(place);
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
        return error.help(help, Vec::new());
    };
    let insert = |at: u32, new_text: &str| fix::Fix {
        at: Origin {
            owner: owner.into(),
            span: Span { start: at, end: at },
        },
        new_text: new_text.to_string(),
    };
    let lend = |reference: &str| vec![insert(span.start, reference), insert(span.end, step)];
    error
        .guess("lend it again with `&mut`", lend("&mut "))
        .guess("or with `&`, to only read", lend("&"))
}

/// The part of a value that `place`, not a whole slot, names last, and what
/// holds it: "a field" of a "struct or tuple" or "an element" of an
/// "array". A field's place is all a step tells, so a tuple's part is one.
fn part_and_holder(place: PlaceRef) -> [&'static str; 2] {
    match place.steps.last() {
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
    .label(owner, declared, "declared without `mut` here")
    .help(
        format!("write `let mut {name}` to assign it more than once"),
        Vec::new(),
    )
}
