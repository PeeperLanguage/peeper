//! What each instruction does, but a call, which changes what runs next
//! (`run_frames`). The operations themselves are `crate::operations`.

use std::borrow::Cow;

use arena::Id;
use bigint::Limbs;

use crate::operations;

use super::ADDRESS_NOT_KNOWN;
use super::Failure;
use super::Halt;
use super::INVALID_ACCESS;
use super::Interpreter;
use super::memory::ReadError;
use super::word;

impl Interpreter<'_> {
    /// Runs the instruction `id`, giving its value, if it has one.
    #[deny(
        clippy::wildcard_enum_match_arm,
        clippy::match_wildcard_for_single_variants
    )]
    pub(super) fn run_instruction(
        &mut self,
        body: &mir::Body,
        id: Id<mir::Instruction>,
    ) -> Result<Option<u128>, Halt> {
        let at = self.first_value + id.index();
        let instruction = &body.instructions[id];
        let value = match &instruction.kind {
            &mir::InstructionKind::Integer {
                operation,
                class,
                left,
                right,
            } => {
                // Only `rawptr + usize` works on the pointer class.
                if class == mir::Class::Pointer && self.memory.is_constant() {
                    let message = "a pointer offset cannot run at compile time, \
                        as it could read an address";
                    return Err(self.fail(message, self.span_of(id)));
                }
                let (left, right) = (self.register(class, left), self.register(class, right));
                let value = operations::integer(operation, self.class_bits(class), &left, &right);
                let value = value.map_err(|message| self.fail(message, self.span_of(id)))?;
                self.hold(at, value)
            }
            &mir::InstructionKind::Float {
                operation,
                class,
                left,
                right,
            } => operations::float(operation, class, self.operand(left), self.operand(right)),
            &mir::InstructionKind::Compare {
                comparison,
                class,
                left,
                right,
            } => {
                if class == mir::Class::Pointer
                    && self.memory.is_constant()
                    && self.operand(left) != 0
                    && self.operand(right) != 0
                {
                    return Err(self.fail(ADDRESS_NOT_KNOWN, self.span_of(id)));
                }
                let (left, right) = (self.register(class, left), self.register(class, right));
                let bits = self.class_bits(class);
                u128::from(operations::compare(comparison, class, bits, &left, &right))
            }
            &mir::InstructionKind::Convert {
                cast,
                from,
                to,
                value,
            } => {
                // `none` stays `none`; any other address could reach an
                // address's bytes.
                if cast == mir::Cast::PointerCast
                    && self.memory.is_constant()
                    && self.operand(value) != 0
                {
                    let message = "a pointer cast cannot run at compile time, \
                        as it could read an address";
                    return Err(self.fail(message, self.span_of(id)));
                }
                let (from_bits, to_bits) = (self.class_bits(from), self.class_bits(to));
                let value = self.register(from, value);
                let value = operations::convert(cast, from, from_bits, to, to_bits, &value);
                self.hold(at, value)
            }
            mir::InstructionKind::Load { class, place } => {
                let read = if instruction.deferred_read
                    && let Some(slot) = self.record_capture_read(place, id)
                {
                    Err(ReadError::Runtime(slot))
                } else {
                    let address = self.address(place, id)?;
                    let size = class.value_bytes(self.target.pointer_bytes());
                    self.memory.bytes(address, size)
                };
                let bytes = match read {
                    Err(ReadError::Runtime(slot)) if instruction.deferred_read => {
                        self.argument_sources.resize(self.registers.len(), None);
                        self.argument_sources[at] = Some(slot);
                        return Ok(None);
                    }
                    Err(error) => return Err(self.read_failure(error, id)),
                    Ok(bytes) => bytes,
                };
                // A loop can reuse the register after an earlier call was skipped.
                if instruction.deferred_read && !self.argument_sources.is_empty() {
                    self.argument_sources[at] = None;
                }
                if let mir::Class::Wide(bits) = *class {
                    let value = Limbs::from_le_bytes(bits, bytes);
                    self.hold(at, operations::RegisterValue::Wide(Cow::Owned(value)))
                } else {
                    word(bytes)
                }
            }
            mir::InstructionKind::Store {
                class,
                place,
                value,
                ..
            } => {
                let address = self.address(place, id)?;
                if let Some(slot) = self.take_argument_source(*value) {
                    let size = class.bytes(self.target.pointer_bytes());
                    self.memory
                        .pass_capture(address, size, slot, &self.captures);
                    return Ok(None);
                }
                let value = self.operand(*value);
                self.store(*class, address, value, id)?;
                return Ok(None);
            }
            mir::InstructionKind::Copy { to, from, size, .. } => {
                let to = self.address(to, id)?;
                self.count_bytes(*size, id)?;
                if instruction.deferred_read
                    && let Some(slot) = self.record_capture_read(from, id)
                {
                    self.memory.pass_capture(to, *size, slot, &self.captures);
                    return Ok(None);
                }
                let from = self.address(from, id)?;
                self.memory
                    .copy(from, to, *size, instruction.deferred_read)
                    .map_err(|error| self.read_failure(error, id))?;
                return Ok(None);
            }
            mir::InstructionKind::CompareBytes { left, right, size } => {
                let (left, right) = (self.address(left, id)?, self.address(right, id)?);
                let size = self.operand(*size) as u64;
                self.count_bytes(size, id)?;
                let left = self.read_bytes(left, size, id)?;
                let right = self.read_bytes(right, size, id)?;
                u128::from(left == right)
            }
            mir::InstructionKind::Address { place, .. }
            | mir::InstructionKind::Borrow { place, .. } => u128::from(self.address(place, id)?),
            mir::InstructionKind::Call { .. } => unreachable!("`run_frames` runs a call"),
            mir::InstructionKind::Check { failed, message } => {
                if self.operand(*failed) != 0 {
                    return Err(self.fail(&**message, self.span_of(id)));
                }
                return Ok(None);
            }
            mir::InstructionKind::Read { place, size } => {
                if instruction.deferred_read {
                    self.record_capture_read(place, id);
                    return Ok(None);
                }
                let address = self.address(place, id)?;
                self.read_bytes(address, *size, id)?;
                return Ok(None);
            }
            mir::InstructionKind::HoldSlot(slot) => {
                if self.is_capture(*slot) {
                    self.hold_capture(*slot, id);
                }
                return Ok(None);
            }
            mir::InstructionKind::Moved { .. } | mir::InstructionKind::Hold(_) => {
                return Ok(None);
            }
            mir::InstructionKind::Dead(slot) => {
                // A program's frame keeps no slot starts: its slots stay put.
                let started = self.frame_mut().slots.get_mut(slot.index());
                if let Some(started) = started.and_then(Option::take) {
                    self.memory.close_block(started.get());
                }
                return Ok(None);
            }
        };
        Ok(Some(value))
    }

    /// Only the entry frame can read an enclosing variable directly.
    fn record_capture_read(
        &mut self,
        place: &mir::Place,
        id: Id<mir::Instruction>,
    ) -> Option<Id<mir::Slot>> {
        if self.captures.slots.is_empty() {
            return None;
        }
        let slot = place
            .as_place_ref()
            .whole_slot()
            .expect("only a whole variable can defer a read");
        if !self.is_capture(slot) {
            return None;
        }
        let index = slot.index();
        let state = &mut self.captures.slots[index];
        // Flow checks moves within the run. The first read checks the
        // incoming value and transfers ownership in the enclosing body.
        if !state.read {
            state.read = true;
            self.capture_uses
                .insert(self.steps, (index, self.span_of(id), mir::CaptureUse::Read));
        } else if !self.frame().called.body.slots[slot].holders.is_empty() {
            self.hold_capture(slot, id);
        }
        Some(slot)
    }

    // No operation in the constant can replace a capture's loans. Only
    // their last use matters, in order with the other arguments' moves.
    fn hold_capture(&mut self, slot: Id<mir::Slot>, id: Id<mir::Instruction>) {
        let index = slot.index();
        if let Some(earlier) = self.captures.slots[index].last_hold.replace(self.steps) {
            self.capture_uses.remove(&earlier);
        }
        self.capture_uses
            .insert(self.steps, (index, self.span_of(id), mir::CaptureUse::Hold));
    }

    /// What `operand`, of `class`, holds.
    fn register(&self, class: mir::Class, operand: mir::Operand) -> operations::RegisterValue<'_> {
        match class {
            mir::Class::Wide(_) => operations::RegisterValue::Wide(Cow::Borrowed(
                &self.wides[self.operand(operand) as usize],
            )),
            _ => operations::RegisterValue::Narrow(self.operand(operand)),
        }
    }

    /// The register at `at` holding `value`: a wide value is kept in
    /// `wides` at `at`.
    pub(super) fn hold(&mut self, at: usize, value: operations::RegisterValue) -> u128 {
        match value {
            operations::RegisterValue::Narrow(value) => value,
            operations::RegisterValue::Wide(limbs) => {
                if self.wides.len() <= at {
                    self.wides.resize(at + 1, Limbs::new(0, &[]));
                }
                self.wides[at] = limbs.into_owned();
                at as u128
            }
        }
    }

    /// The address of `place`: its root, then each step, reading the
    /// pointer at each `Through`. A sum wraps at the pointer's width, as
    /// any number a raw pointer holds may be wrong: the access that follows
    /// is what refuses it.
    pub(super) fn address(
        &mut self,
        place: &mir::Place,
        id: Id<mir::Instruction>,
    ) -> Result<u64, Halt> {
        let mut address = match place.root {
            mir::Root::Slot(slot) => self.slot_address(slot, id)?,
            mir::Root::At(operand) => self.operand(operand) as u64,
            mir::Root::Result => self.registers[self.first_register] as u64,
        };
        let wrap = operations::mask(self.target.pointer_bits) as u64;
        for &step in &place.steps {
            address = match step {
                mir::Step::Offset(bytes) | mir::Step::Field { offset: bytes, .. } => {
                    address.wrapping_add(bytes) & wrap
                }
                mir::Step::Through { .. } => {
                    word(self.read_bytes(address, self.target.pointer_bytes(), id)?) as u64
                }
                mir::Step::Index { index, size, .. } | mir::Step::From { index, size, .. } => {
                    let offset = (self.operand(index) as u64).wrapping_mul(size);
                    address.wrapping_add(offset) & wrap
                }
            };
        }
        Ok(address)
    }

    /// The `length` bytes at `address`, or the run stops at the instruction `id`.
    pub(super) fn read_bytes(
        &self,
        address: u64,
        length: u64,
        id: Id<mir::Instruction>,
    ) -> Result<&[u8], Halt> {
        self.memory
            .bytes(address, length)
            .map_err(|error| self.read_failure(error, id))
    }

    fn read_failure(&self, error: ReadError, id: Id<mir::Instruction>) -> Halt {
        match error {
            ReadError::Runtime(slot) => Halt::Failed(Failure::RuntimeVariable {
                index: slot.index(),
            }),
            ReadError::Invalid => self.fail(INVALID_ACCESS, self.span_of(id)),
        }
    }

    /// Keeps `value`, a register of `class`, at `address`.
    fn store(
        &mut self,
        class: mir::Class,
        address: u64,
        value: u128,
        id: Id<mir::Instruction>,
    ) -> Result<(), Halt> {
        let size = class.value_bytes(self.target.pointer_bytes());
        let Some(bytes) = self.memory.bytes_mut(address, size) else {
            return Err(self.fail(INVALID_ACCESS, self.span_of(id)));
        };
        match class {
            mir::Class::Wide(_) => self.wides[value as usize].write_le_bytes(bytes),
            _ => bytes.copy_from_slice(&value.to_le_bytes()[..size as usize]),
        }
        Ok(())
    }
}
