//! Returned addresses (T0036): what a function returns may not hold the
//! address of its own storage, which is gone once it returns, however the
//! address got there: through a variable, a part of a struct, tuple or
//! array, a reference, or a write through a pointer, on any path.
//!
//! Forward dataflow over one function finds, for each pointer word kept in
//! its slots and each register giving a pointer, where in its slots it may
//! point: a slot, and the offset there when known. Each block is then run
//! again, and a value written to the result kept in memory, or returned,
//! must point to none.
//!
//! When unsure, it forgets: it misses an address rather than refuse a
//! program that returns none.
//!
//! - A write to one known spot replaces what is there; to several, adds to
//!   each; at an unknown offset, forgets what the slot holds.
//! - A read at an unknown offset gives nothing known.
//! - An offset is unknown at an index only the program knows (unless the
//!   array has one element), after `rawptr + n`, and in an address taken
//!   further in than what a pointer points to (`&s[1..]`, `@p.*.b`), so the
//!   facts stay few and loops settle.
//! - A call, or a write through a pointer to none known, forgets what every
//!   slot a pointer reaches holds.
//! - What a call returns holds nothing: `return id(@x)` is not followed.
//!
//! References are followed too, as `@r.*` points where `r` does, but only
//! an address made by `@` is reported: a returned reference is the loan
//! check's, and no reference becomes a raw pointer. So a pointer is checked
//! beside a reference in the same result. The checker refuses `return @x`
//! itself, so an uncalled generic, whose body is never lowered, is refused
//! too.

use std::collections::BTreeMap;
use std::collections::BTreeSet;
use std::ops::Range;

use arena::Id;
use diagnostics::Diagnostic;
use mir::InstructionKind;
use mir::Operand;
use mir::Place;
use mir::Root;
use mir::Step;
use source::Span;

/// A byte of the function's storage: a slot and an offset into it.
type Spot = (Id<mir::Slot>, u64);

/// Where a pointer may point: a slot, and the offset into it when known.
type Target = (Id<mir::Slot>, Option<u64>);

/// What a pointer word or value may point to: what `@` made, which this
/// check reports, and what `&` made, which only the loan check reports. An
/// enum's payload word may hold either, one on each path.
#[derive(Clone, Default, PartialEq)]
struct Pointer {
    raw: BTreeSet<Target>,
    borrowed: BTreeSet<Target>,
}

impl Pointer {
    fn extend(&mut self, other: &Pointer) {
        self.raw.extend(&other.raw);
        self.borrowed.extend(&other.borrowed);
    }

    /// Every target, which a place through the pointer may be at.
    fn targets(&self) -> BTreeSet<Target> {
        self.raw.union(&self.borrowed).copied().collect()
    }

    fn is_empty(&self) -> bool {
        self.raw.is_empty() && self.borrowed.is_empty()
    }
}

/// Reports each slot of `body` whose address it may return, on a target
/// whose pointers are `pointer_bytes` wide.
pub fn report_returned_addresses(
    body: &mir::Body,
    pointer_bytes: u64,
    diagnostics: &mut Vec<Diagnostic>,
) {
    let takes_address = |id| matches!(body.instructions[id].kind, InstructionKind::Address { .. });
    if body.signature.result.is_none() || !body.instructions.ids().any(takes_address) {
        return;
    }
    let instructions = |block: Id<mir::Block>| body.lists.items(body.blocks[block].instructions);
    let starts = crate::dataflow(
        body.blocks.len(),
        [(Id::from_index(0), Facts::default())],
        |block| body.blocks[block].terminator.targets(),
        |block, facts| {
            for id in instructions(block) {
                facts.step(body, pointer_bytes, id);
            }
        },
        Facts::join,
    );
    // Each slot is reported once, where it is first seen returned.
    let mut returned: BTreeMap<Id<mir::Slot>, Span> = BTreeMap::new();
    for (block, start) in body.blocks.ids().zip(starts) {
        let Some(mut facts) = start else {
            continue;
        };
        for id in instructions(block) {
            let written: Vec<Pointer> = match &body.instructions[id].kind {
                InstructionKind::Store { place, value, .. } if place.root == Root::Result => {
                    vec![facts.value(*value)]
                }
                InstructionKind::Copy { to, from, size, .. } if to.root == Root::Result => {
                    facts.words_in(from, *size).into_values().collect()
                }
                _ => Vec::new(),
            };
            for &(slot, _) in written.iter().flat_map(|pointer| &pointer.raw) {
                returned.entry(slot).or_insert(body.instructions.span(id));
            }
            facts.step(body, pointer_bytes, id);
        }
        if let mir::Terminator::Return {
            value: Some(value),
            span,
        } = body.blocks[block].terminator
        {
            for (slot, _) in facts.value(value).raw {
                returned.entry(slot).or_insert(span);
            }
        }
    }
    let owner = body.declaration;
    for (slot, span) in returned {
        let name = crate::slot_name(body, slot);
        let message =
            format!("returns a pointer to {name}, which is gone once the function returns");
        let error =
            Diagnostic::new(diagnostics::LOCAL_ADDRESS_RETURNED, message).label(owner, span, "");
        diagnostics.push(match body.slots[slot].name {
            Some(_) => error.label(owner, body.slots.span(slot), "declared here"),
            None => error,
        });
    }
}

/// What may point into the function's own slots at one point: each pointer
/// word kept in a slot, by its spot, and each register giving a pointer,
/// with where each may point. One that points to none is left out.
#[derive(Clone, Default, PartialEq)]
struct Facts {
    words: BTreeMap<Spot, Pointer>,
    values: BTreeMap<Id<mir::Instruction>, Pointer>,
}

impl Facts {
    /// Where paths meet: what either gives.
    fn join(&self, other: &Facts) -> Facts {
        let mut joined = self.clone();
        for (spot, pointer) in &other.words {
            joined.words.entry(*spot).or_default().extend(pointer);
        }
        for (id, pointer) in &other.values {
            joined.values.entry(*id).or_default().extend(pointer);
        }
        joined
    }

    fn value(&self, operand: Operand) -> Pointer {
        match operand {
            Operand::Value(id) => self.values.get(&id).cloned().unwrap_or_default(),
            Operand::Constant { .. } | Operand::Parameter(_) | Operand::Global(_) => {
                Pointer::default()
            }
        }
    }

    fn step(&mut self, body: &mir::Body, pointer_bytes: u64, id: Id<mir::Instruction>) {
        let given = match &body.instructions[id].kind {
            // Further in than what a pointer points to, the offset is
            // unknown: `s = &s[1..]` in a loop would make a new one on every
            // pass. A step like `&s[0..]` keeps the same address.
            InstructionKind::Address { place, .. } | InstructionKind::Borrow { place, .. } => {
                let targets = self.targets(place);
                let after_pointer = match place.steps.iter().rposition(Step::is_through) {
                    Some(last) => &place.steps[last + 1..],
                    None if matches!(place.root, Root::At(_)) => &place.steps[..],
                    None => &[],
                };
                let targets = if after_pointer
                    .iter()
                    .any(|step| step.constant_offset() != Some(0))
                {
                    targets.into_iter().map(|(slot, _)| (slot, None)).collect()
                } else {
                    targets
                };
                match body.instructions[id].kind {
                    InstructionKind::Address { .. } => Pointer {
                        raw: targets,
                        ..Pointer::default()
                    },
                    _ => Pointer {
                        borrowed: targets,
                        ..Pointer::default()
                    },
                }
            }
            InstructionKind::Load {
                class: mir::Class::Pointer,
                place,
            } => self.read(&self.targets(place)),
            InstructionKind::Convert {
                cast: mir::Cast::PointerCast,
                value,
                ..
            } => self.value(*value),
            // `rawptr + n`: somewhere in the same slot.
            InstructionKind::Integer {
                class: mir::Class::Pointer,
                left,
                right,
                ..
            } => {
                let mut pointer = self.value(*left);
                pointer.extend(&self.value(*right));
                let somewhere = |targets: BTreeSet<Target>| -> BTreeSet<Target> {
                    targets.into_iter().map(|(slot, _)| (slot, None)).collect()
                };
                Pointer {
                    raw: somewhere(pointer.raw),
                    borrowed: somewhere(pointer.borrowed),
                }
            }
            InstructionKind::Store {
                class,
                place,
                value,
                ..
            } => {
                let stored = BTreeMap::from([(0, self.value(*value))]);
                return self.write(place, class.bytes(pointer_bytes), stored);
            }
            InstructionKind::Copy { to, from, size, .. } => {
                let copied = self.words_in(from, *size);
                return self.write(to, *size, copied);
            }
            InstructionKind::Call { result, .. } => {
                self.forget_reached();
                if let Some((place, size)) = result {
                    self.write(place, *size, BTreeMap::new());
                }
                return;
            }
            InstructionKind::Dead(slot) => return self.forget(*slot, 0..u64::MAX),
            InstructionKind::Load { .. }
            | InstructionKind::Convert { .. }
            | InstructionKind::Integer { .. }
            | InstructionKind::Float { .. }
            | InstructionKind::Compare { .. }
            | InstructionKind::CompareBytes { .. }
            | InstructionKind::Check { .. }
            | InstructionKind::Locate(_)
            | InstructionKind::Read { .. }
            | InstructionKind::Moved { .. }
            | InstructionKind::Hold(_)
            | InstructionKind::HoldPlace { .. } => return,
        };
        if given.is_empty() {
            self.values.remove(&id);
        } else {
            self.values.insert(id, given);
        }
    }

    /// Where `place` may be, following each pointer it goes through. No
    /// target for the result kept in memory, nor through a pointer that was
    /// forgotten or read where it is not followed.
    fn targets(&self, place: &Place) -> BTreeSet<Target> {
        let mut targets = match place.root {
            Root::Slot(slot) => BTreeSet::from([(slot, Some(0))]),
            Root::At(address) => self.value(address).targets(),
            Root::Result => return BTreeSet::new(),
        };
        for step in &place.steps {
            if step.is_through() {
                targets = self.read(&targets).targets();
                continue;
            }
            let shift = match step.constant_offset() {
                Some(0) => continue,
                // Only element zero can be accessed through a one-element array.
                None if matches!(
                    step,
                    Step::Index { count: Some(1), .. } | Step::From { limit: 1, .. }
                ) =>
                {
                    continue;
                }
                shift => shift,
            };
            targets = (targets.into_iter())
                .map(|(slot, offset)| {
                    (
                        slot,
                        offset.zip(shift).map(|(offset, shift)| offset + shift),
                    )
                })
                .collect();
        }
        targets
    }

    /// What the pointer words at `targets` may point to; none known at an
    /// unknown offset.
    fn read(&self, targets: &BTreeSet<Target>) -> Pointer {
        let mut read = Pointer::default();
        for &(slot, offset) in targets {
            if let Some(pointer) = offset.and_then(|offset| self.words.get(&(slot, offset))) {
                read.extend(pointer);
            }
        }
        read
    }

    /// The pointer words in the `size` bytes at `place`, by their offset
    /// there, with what each may point to; none at an unknown offset.
    fn words_in(&self, place: &Place, size: u64) -> BTreeMap<u64, Pointer> {
        let mut words: BTreeMap<u64, Pointer> = BTreeMap::new();
        for (slot, start) in self.targets(place) {
            let Some(start) = start else {
                continue;
            };
            for (&(_, offset), pointer) in self.words.range((slot, start)..(slot, start + size)) {
                words.entry(offset - start).or_default().extend(pointer);
            }
        }
        words
    }

    /// The `size` bytes at `place` written with `words`, by their offset
    /// there: at one known spot, they replace what is there; at one of
    /// several, they add to each; at an unknown offset, the slot's words
    /// are forgotten; through a pointer to none known, every reached slot's.
    fn write(&mut self, place: &Place, size: u64, words: BTreeMap<u64, Pointer>) {
        if place.root == Root::Result {
            return;
        }
        let targets = self.targets(place);
        if targets.is_empty() {
            return self.forget_reached();
        }
        if let Some(&(slot, Some(start))) = targets.first()
            && targets.len() == 1
        {
            self.forget(slot, start..start + size);
        }
        for (slot, start) in targets {
            let Some(start) = start else {
                self.forget(slot, 0..u64::MAX);
                continue;
            };
            for (offset, pointer) in words.iter().filter(|(_, pointer)| !pointer.is_empty()) {
                self.words
                    .entry((slot, start + offset))
                    .or_default()
                    .extend(pointer);
            }
        }
    }

    /// Forgets the pointer words of `slot` at offsets in `bytes`.
    fn forget(&mut self, slot: Id<mir::Slot>, bytes: Range<u64>) {
        let forgotten: Vec<Spot> = (self.words.range((slot, bytes.start)..(slot, bytes.end)))
            .map(|(spot, _)| *spot)
            .collect();
        for spot in forgotten {
            self.words.remove(&spot);
        }
    }

    /// After a call, or a write through a pointer to none known, what any
    /// slot a pointer reaches holds may have changed.
    fn forget_reached(&mut self) {
        let reached: BTreeSet<Id<mir::Slot>> = (self.words.values().chain(self.values.values()))
            .flat_map(|pointer| pointer.raw.iter().chain(&pointer.borrowed))
            .map(|&(slot, _)| slot)
            .collect();
        self.words.retain(|(slot, _), _| !reached.contains(slot));
    }
}
