//! Running a function's MIR (the `mir` crate) with no backend: a
//! constant's call (`run_function`), or a whole program (`program::run`).
//! The run knows registers and bytes, never a type. Only the final constant
//! result is read through a caller-supplied `ConstantShape`. Each operation
//! means what LLVM's does, as the compiled program would compute it.
//!
//! Memory (`memory::Memory`) is bytes laid out as the MIR says, so
//! references, slices and raw pointers are real addresses; a constant's run
//! gives each slot, each time it starts, a new block, closed at its `Dead`,
//! so an address of a slot that ended reaches nothing. A call is a `Frame`
//! on a list, so a program's recursion uses no Rust stack and the run ends
//! with an error before any limit of the host.

mod instructions;
mod memory;
pub mod program;

use std::borrow::Cow;
use std::num::NonZeroU64;
use std::rc::Rc;
use std::sync::Arc;

use arena::Id;
use bigint::Limbs;
use ids::DeclarationCopy;
use ids::DefId;
use machine::Machine;
use mir::Block;
use mir::Body;
use mir::Callee;
use mir::Class;
use mir::Global;
use mir::Instruction;
use mir::InstructionKind;
use mir::Operand;
use mir::Passing;
use mir::Place;
use mir::Signature;
use mir::Slot;
use mir::Terminator;
use mir::constant;
use mir::constant_value;
use rustc_hash::FxHashMap;
use source::Span;

use crate::operations;
use crate::operations::RegisterValue;
use memory::Memory;
use program::Host;

/// How many instructions and terminators a constant's call may run, so an
/// endless loop stops with an error instead of hanging the compiler or an
/// editor. A copy counts a step for each `BYTES_PER_STEP` bytes too.
const CONSTANT_STEP_LIMIT: u32 = 1_000_000;

/// How many steps a program may run: more than any page should wait for, so a
/// page's own time limit usually ends a program first.
const PROGRAM_STEP_LIMIT: u32 = 2_000_000_000;

/// How many bytes a copy moves for each step it counts as: about what one
/// step costs, as copying is far faster than running an instruction.
const BYTES_PER_STEP: u64 = 256;

/// How many calls may be running at once. A recursion that never ends meets
/// this or `REGISTER_LIMIT` long before a step limit, as each call is a few
/// steps.
const CALL_LIMIT: usize = 100_000;

/// How many arguments and values all running calls may hold, so a large
/// function that recurses cheaply stops before the host runs out of memory.
const REGISTER_LIMIT: usize = 1 << 20;

const INVALID_ACCESS: &str = "this reads or writes memory the program does not own";

/// Why a constant's run stops where it would read an address, not only use one.
pub const ADDRESS_NOT_KNOWN: &str = "an address is known only when the program runs";

const OUT_OF_STACK: &str = "this ran out of stack";
pub const AGGREGATE_LIMIT: &str =
    "aggregate constant exceeds the compile-time size or nesting limit";

/// How the final constant result sits in a register or in memory.
#[derive(Clone, Debug)]
pub enum ConstantShape {
    Bool,
    Integer(u32),
    Float(Class),
    /// A raw pointer, whose only constant is `none`.
    RawPointer,
    CString,
    Str,
    Array {
        length: u64,
        stride: u64,
        element: Box<ConstantShape>,
    },
    /// Fields in payload order, each with its byte offset.
    Record(Box<[(u64, ConstantShape)]>),
    /// An enum value: its tag, an unsigned integer of `tag` bits at its
    /// start, then the payload at `payload_offset` of the case the tag
    /// names, given as `[tag]` or `[tag, payload]`.
    Variants {
        tag: u32,
        payload_offset: u64,
        payloads: Box<[Option<ConstantShape>]>,
    },
    /// The address of a value of `size` bytes.
    Reference {
        target: Box<ConstantShape>,
        size: u64,
    },
    /// The address, then the count, of elements `stride` bytes apart.
    Slice {
        element: Box<ConstantShape>,
        stride: u64,
    },
}

impl ConstantShape {
    /// Budget the expanded fixed-size payload without walking every array
    /// element. String bytes and a slice's elements are charged when their
    /// length is known.
    fn fixed_payload_cost(&self, depth: usize, limit: usize) -> Option<usize> {
        let limit = limit.checked_sub(constant::AGGREGATE_VALUE_COST)?;
        let extra = match self {
            ConstantShape::Array {
                length, element, ..
            } => element.elements_cost(*length, depth.checked_sub(1)?, limit)?,
            ConstantShape::Record(fields) => {
                let depth = depth.checked_sub(1)?;
                let mut remaining = limit;
                for (_, field) in fields.iter() {
                    remaining -= field.fixed_payload_cost(depth, remaining)?;
                }
                limit - remaining
            }
            // Its tag, and the largest payload, as which case it is is known
            // only when it is read.
            ConstantShape::Variants { tag, payloads, .. } => {
                let depth = depth.checked_sub(1)?;
                let tag = ConstantShape::Integer(*tag).fixed_payload_cost(depth, limit)?;
                let mut largest = 0;
                for payload in payloads.iter().flatten() {
                    largest = largest.max(payload.fixed_payload_cost(depth, limit - tag)?);
                }
                tag + largest
            }
            ConstantShape::Reference { target, .. } => {
                target.fixed_payload_cost(depth.checked_sub(1)?, limit)?
            }
            // `Limbs::as_slice` includes both inline limbs even for narrow integers.
            ConstantShape::Integer(width) => width.div_ceil(64).max(2) as usize * size_of::<u64>(),
            _ => 0,
        };
        (extra <= limit).then_some(constant::AGGREGATE_VALUE_COST + extra)
    }

    /// An array or slice needs one payload per element, even at zero stride.
    fn elements_cost(&self, length: u64, depth: usize, limit: usize) -> Option<usize> {
        match usize::try_from(length).ok()? {
            0 => Some(0),
            count => Some(self.fixed_payload_cost(depth, limit / count)? * count),
        }
    }
}

#[derive(Clone, Copy)]
enum ConstantLocation<'a> {
    Register(u128),
    /// A slice of the caller's result block, not an unbounded address.
    Memory(&'a [u8]),
}

impl<'a> ConstantLocation<'a> {
    fn offset(self, offset: u64) -> Result<Self, &'static str> {
        let ConstantLocation::Memory(bytes) = self else {
            return Err(INVALID_ACCESS);
        };
        let offset = usize::try_from(offset).map_err(|_| INVALID_ACCESS)?;
        Ok(ConstantLocation::Memory(
            bytes.get(offset..).ok_or(INVALID_ACCESS)?,
        ))
    }

    fn bits(self, class: Class, pointer: u64) -> Result<u128, &'static str> {
        match self {
            ConstantLocation::Register(bits) => Ok(bits),
            ConstantLocation::Memory(bytes) => {
                let size = class.bytes(pointer) as usize;
                Ok(word(bytes.get(..size).ok_or(INVALID_ACCESS)?))
            }
        }
    }
}

/// A register-sized value read from its little-endian bytes.
fn word(bytes: &[u8]) -> u128 {
    let mut value = [0; 16];
    value[..bytes.len()].copy_from_slice(bytes);
    u128::from_le_bytes(value)
}

/// Why a run stopped before producing a value.
#[derive(Debug)]
pub enum Failure {
    /// It stopped with `message`.
    Stopped {
        message: String,
        function: DefId,
        span: Span,
    },
    /// It called `callee`, a function or one of its copies, for which
    /// `mir_of` gave no MIR: the caller of `run_function` knows why.
    NoMir {
        callee: DeclarationCopy,
        function: DefId,
        span: Span,
    },
    /// The constant expression accessed an outer runtime variable in its
    /// entry frame's prefix of unavailable slots.
    RuntimeVariable { index: usize },
}

impl Failure {
    fn at_entry(body: &Body, message: impl Into<String>) -> Self {
        Self::Stopped {
            message: message.into(),
            function: body.declaration,
            span: body.blocks.span(Id::from_index(0)),
        }
    }
}

/// Why a run left its calls before the first returned.
enum Halt {
    Failed(Failure),
    /// The entry check already diagnosed this instruction.
    Rejected,
    /// A program ended itself with this exit code (`program::run`).
    Exited(i32),
}

/// Where the functions' addresses start: above all data, inside 32 bits,
/// so no load or store reaches one and every target's pointers hold it.
const FUNCTIONS_START: u64 = 1 << 31;
/// How far apart two functions' addresses are.
const FUNCTION_STRIDE: u64 = 16;

type MarkBytes<'a> = &'a dyn Fn(usize, &[u64], &mut [bool]);

/// Runtime variables at the start of a constant's frame. The layout
/// owner identifies value bytes only when a private copy is needed.
pub struct Captures<'a> {
    count: usize,
    mark_bytes: MarkBytes<'a>,
}

struct CaptureState {
    first: (u64, Span),
    last_hold: Option<(u64, Span)>,
}

impl<'a> Captures<'a> {
    pub fn new(count: usize, mark_bytes: MarkBytes<'a>) -> Self {
        Self { count, mark_bytes }
    }
}

impl Default for Captures<'_> {
    fn default() -> Self {
        Self::new(0, &|_, _, _| unreachable!("no captures"))
    }
}

/// The computed value and the uses of outer variables in execution order.
/// Indices refer to the entry frame's capture slots.
#[derive(Debug)]
pub struct Evaluation {
    pub value: constant::Value,
    pub capture_uses: Vec<(usize, Span, mir::CaptureUse)>,
}

/// Run the argument-free constant expression in `body` on `target` and
/// extract its result using `result`, or `None` for a body without a result.
/// The first slots stand for `captures`, outer runtime variables with
/// no storage. Callees use the ordinary MIR ABI and are resolved by `mir_of`.
/// `check` sees selected entry instructions and the return before extraction.
pub fn run_function(
    body: &Arc<Body>,
    result: &ConstantShape,
    captures: Captures<'_>,
    target: &Machine,
    mir_of: MirOf<'_>,
    check: Option<mir::EntryCheck<'_>>,
) -> Result<Option<Evaluation>, Failure> {
    debug_assert!(body.signature.parameters.is_empty());
    let mut run = Interpreter::new(target, mir_of, Memory::for_constant());
    run.captures = captures;
    // A result kept in memory is written where the hidden first argument
    // points.
    let kept_at = match body.signature.result {
        Some(Passing::Memory { size, .. }) => {
            let at = run
                .memory
                .open_block(size)
                .ok_or_else(|| Failure::at_entry(body, OUT_OF_STACK))?;
            run.registers.push(u128::from(at));
            Some((at, size))
        }
        _ => None,
    };

    let (value, returned_at) = match run.run_frames(body, check) {
        Ok(returned) => returned,
        Err(Halt::Rejected) => return Ok(None),
        Err(Halt::Failed(failure)) => return Err(failure),
        Err(Halt::Exited(_)) => unreachable!("only a program's C call exits"),
    };
    let failed = |message: &str| Failure::Stopped {
        message: message.to_owned(),
        function: body.declaration,
        span: returned_at,
    };
    let location = match (value, kept_at) {
        (_, Some((at, size))) => ConstantLocation::Memory(
            run.memory
                .bytes(at, size)
                .map_err(|_| failed(INVALID_ACCESS))?,
        ),
        (Some(bits), None) => ConstantLocation::Register(bits),
        (None, None) => return Ok(None),
    };
    let mut remaining = usize::MAX;
    if matches!(
        result,
        ConstantShape::Array { .. }
            | ConstantShape::Record(_)
            | ConstantShape::Variants { .. }
            | ConstantShape::Reference { .. }
            | ConstantShape::Slice { .. }
    ) {
        // The payload budget counts the children, not the root node.
        let limit = constant::AGGREGATE_BUDGET + constant::AGGREGATE_VALUE_COST;
        let fixed = result
            .fixed_payload_cost(constant::MAX_AGGREGATE_DEPTH, limit)
            .ok_or_else(|| failed(AGGREGATE_LIMIT))?;
        remaining = limit - fixed;
    }
    let constant = run
        .constant_of(result, location, &mut remaining)
        .map_err(failed)?;
    // A use of one field must not hide a later move of its parent.
    let mut uses = Vec::with_capacity(run.capture_uses.len());
    for ((slot, usage), state) in run.capture_uses {
        if let Some((step, at)) = state.last_hold {
            let hold = mir::CaptureUse::Hold(usage.parts().into());
            uses.push((step, (slot, at, hold)));
        }
        let (step, at) = state.first;
        uses.push((step, (slot, at, usage)));
    }
    uses.sort_unstable_by_key(|&(step, _)| step);
    Ok(Some(Evaluation {
        value: constant,
        capture_uses: uses.into_iter().map(|(_, usage)| usage).collect(),
    }))
}

/// The first call can build its body. Active frames keep their MIR while
/// the compiler prepares further functions.
pub type MirOf<'f> = &'f mut dyn FnMut(DeclarationCopy) -> Option<Arc<Body>>;

/// A function and its frame layout, shared by all its calls in one run.
struct Called {
    body: Arc<Body>,
    slots: Vec<u64>,
    size: u64,
    globals: Vec<u64>,
}

/// One running call.
struct Frame {
    called: Rc<Called>,
    start: u64, // where the room for its frame starts; a program keeps its slots there
    /// In a constant's run, where each slot is now, if it started; empty in
    /// a program's, whose slots stay at `called.slots` from `start`.
    slots: Vec<Option<NonZeroU64>>,
    /// The caller's `first_register` and `first_value`, put back on return.
    caller_first_register: usize,
    caller_first_value: usize,
    block: Id<Block>,
    next: usize,                     // how many of the block's instructions have run
    result: Option<Id<Instruction>>, // the call in the frame below
}

struct Interpreter<'f> {
    target: &'f Machine,
    mir_of: MirOf<'f>,
    steps: u64, // run so far, by every call; past the limit the run stops, so it cannot wrap
    host: Host, // what a program printed; a constant's call prints nothing
    memory: Memory,
    captures: Captures<'f>,
    capture_uses: FxHashMap<(usize, mir::CaptureUse), CaptureState>,
    // The capture behind each pending argument register, until it reaches its private slot.
    argument_sources: Vec<Option<Id<Slot>>>,
    /// Each function called so far: its body and layout, or `None` when
    /// `mir_of` gives it no body; asked once each.
    called: FxHashMap<DeclarationCopy, Option<Rc<Called>>>,
    /// The functions whose addresses a method table holds, in the order of
    /// their addresses from `FUNCTIONS_START`.
    functions: Vec<DeclarationCopy>,
    frames: Vec<Frame>,
    /// Of every frame, the running one last. A register holds an integer
    /// of up to 128 bits, a float's bits or an address, with the bits above
    /// its class zero; one of the class `Wide` holds where in `wides` its
    /// value is.
    registers: Vec<u128>,
    /// The value of each register of the class `Wide`, at the register's
    /// own index (`hold`), so a loop writes over its last value.
    wides: Vec<Limbs>,
    first_register: usize, // where the running call's arguments start
    first_value: usize,    // where its instructions' values start, after its arguments
}

impl<'f> Interpreter<'f> {
    fn new(target: &'f Machine, mir_of: MirOf<'f>, memory: Memory) -> Self {
        Interpreter {
            target,
            mir_of,
            steps: 0,
            memory,
            captures: Captures::default(),
            capture_uses: FxHashMap::default(),
            argument_sources: Vec::new(),
            host: Host::default(),
            called: FxHashMap::default(),
            functions: Vec::new(),
            frames: Vec::new(),
            registers: Vec::new(),
            wides: Vec::new(),
            first_register: 0,
            first_value: 0,
        }
    }

    fn frame(&self) -> &Frame {
        self.frames.last().expect("a run has a frame")
    }

    fn frame_mut(&mut self) -> &mut Frame {
        self.frames.last_mut().expect("a run has a frame")
    }

    /// The run stopped at `span` with `message`.
    fn fail(&self, message: impl Into<String>, span: Span) -> Halt {
        Halt::Failed(Failure::Stopped {
            message: message.into(),
            function: self.frame().called.body.declaration,
            span,
        })
    }

    fn missing_body(&self, callee: DeclarationCopy, id: Id<Instruction>) -> Halt {
        Halt::Failed(Failure::NoMir {
            callee,
            function: self.frame().called.body.declaration,
            span: self.span_of(id),
        })
    }

    /// How many bits a register of `class` holds; a float's are its bits.
    fn class_bits(&self, class: Class) -> u32 {
        match class {
            Class::Pointer => self.target.pointer_bits,
            class => class.bits(),
        }
    }

    /// Where the running call's instruction `id` is written: looked up
    /// only when the run stops there.
    fn span_of(&self, id: Id<Instruction>) -> Span {
        self.frame().called.body.instructions.span(id)
    }

    /// Counts `steps` more steps: an error past the limit of a constant's
    /// call or of a program's run.
    fn count_steps(&mut self, steps: u64) -> Result<(), String> {
        self.steps += steps;
        let limit = if self.memory.is_constant() {
            CONSTANT_STEP_LIMIT
        } else {
            PROGRAM_STEP_LIMIT
        };
        if self.steps > u64::from(limit) {
            return Err(format!("this ran more than {limit} steps"));
        }
        Ok(())
    }

    /// Counts the work of `bytes` bytes the instruction `id` reads or writes.
    fn count_bytes(&mut self, bytes: u64, id: Id<Instruction>) -> Result<(), Halt> {
        let counted = self.count_steps(bytes / BYTES_PER_STEP);
        counted.map_err(|message| self.fail(message, self.span_of(id)))
    }

    /// The body and layout of `function`, the first time it is called
    /// worked out and kept; `None` when it has no body.
    fn called(&mut self, function: DeclarationCopy) -> Option<Rc<Called>> {
        if let Some(called) = self.called.get(&function) {
            return called.clone();
        }
        let called = (self.mir_of)(function).map(|body| self.lay_out(body, 0));
        self.called.insert(function, called.clone());
        called
    }

    /// Where the slots and globals of `body` are, its globals placed in the
    /// run's data. Keep slot indices stable without reserving space for
    /// captures that execution cannot access, or for a parameter passed in
    /// memory, which is at the caller's copy (`slot_address`).
    fn lay_out(&mut self, body: Arc<Body>, unavailable: usize) -> Rc<Called> {
        let mut size = 0u64;
        let slots = (body.slots.ids())
            .map(|id| {
                if id.index() < unavailable || body.parameter_in_memory(id).is_some() {
                    return 0;
                }
                let slot = &body.slots[id];
                let offset = size.next_multiple_of(slot.align);
                size = offset.saturating_add(slot.size);
                offset
            })
            .collect();
        let pointer = self.target.pointer_bytes() as usize;
        let place = |bytes: &mut [u8], offset: usize, address: u64| {
            bytes[offset..][..pointer].copy_from_slice(&address.to_le_bytes()[..pointer]);
        };
        let mut globals = Vec::with_capacity(body.globals.len());
        for global in &body.globals {
            let address = match global {
                Global::Bytes(bytes) => self.memory.string_address(bytes),
                Global::Data {
                    bytes, addresses, ..
                } => {
                    let mut bytes = bytes.clone();
                    for &(offset, pointed) in addresses {
                        place(&mut bytes, offset as usize, globals[pointed as usize]);
                    }
                    self.memory.string_address(&bytes)
                }
                Global::Functions(functions) => {
                    let mut addresses = vec![0; functions.len() * pointer];
                    for (index, &(function, _)) in functions.iter().enumerate() {
                        let address = self.function_address(function);
                        place(&mut addresses, index * pointer, address);
                    }
                    self.memory.string_address(&addresses)
                }
            };
            globals.push(address);
        }
        Rc::new(Called {
            body,
            slots,
            size,
            globals,
        })
    }

    /// The address of `function`, given it the first time.
    fn function_address(&mut self, function: DeclarationCopy) -> u64 {
        let known = self.functions.iter().position(|&known| known == function);
        let index = known.unwrap_or_else(|| {
            self.functions.push(function);
            self.functions.len() - 1
        });
        FUNCTIONS_START + index as u64 * FUNCTION_STRIDE
    }

    /// Starts `called` with arguments in the registers from `first_register` on.
    /// The caller's memory stops at `end` and its `result` receives the return value.
    fn push_frame(
        &mut self,
        called: Rc<Called>,
        result: Option<Id<Instruction>>,
        end: u64,
        first_register: usize,
    ) -> Result<(), String> {
        if self.frames.len() == CALL_LIMIT {
            return Err(format!("this went {CALL_LIMIT} calls deep"));
        }
        let first_value = self.registers.len();
        let used = first_value + called.body.instructions.len();
        // A call holds room for its whole frame, as on a machine, so too
        // big a frame stops the call; a constant's run gives each slot its
        // own block too, each time it starts (`slot_address`).
        let start = self.memory.enter_call(end, called.size);
        let Some(start) = start.filter(|_| used <= REGISTER_LIMIT) else {
            return Err(OUT_OF_STACK.to_owned());
        };
        self.registers.resize(used, 0);
        if !self.argument_sources.is_empty() {
            self.argument_sources.resize(used, None);
        }
        let slots = if self.memory.is_constant() {
            vec![None; called.body.slots.len()]
        } else {
            Vec::new()
        };
        self.frames.push(Frame {
            called,
            start,
            slots,
            caller_first_register: self.first_register,
            caller_first_value: self.first_value,
            block: Id::from_index(0),
            next: 0,
            result,
        });
        self.first_register = first_register;
        self.first_value = first_value;
        Ok(())
    }

    /// Runs `body` with the current registers as arguments, giving what
    /// it returned and where.
    fn run_frames(
        &mut self,
        body: &Arc<Body>,
        mut check: Option<mir::EntryCheck<'_>>,
    ) -> Result<(Option<u128>, Span), Halt> {
        let called = self.lay_out(Arc::clone(body), self.captures.count);
        self.push_frame(called, None, memory::STACK_START, 0)
            .map_err(|message| Halt::Failed(Failure::at_entry(body, message)))?;
        'frames: loop {
            let frame = self.frame();
            let called = Rc::clone(&frame.called);
            let body = &called.body;
            let (block_id, done) = (frame.block, frame.next);
            let block = &body.blocks[block_id];
            let instructions = body.lists.items(block.instructions);
            let mut entry = check.as_mut().filter(|_| self.frames.len() == 1);
            for (index, id) in instructions.enumerate().skip(done) {
                let counted = self.count_steps(1);
                counted.map_err(|message| self.fail(message, self.span_of(id)))?;
                let rejected = entry.as_mut().is_some_and(|check| {
                    check.watched[id.index()] && !(check.visit)(block_id, index, id)
                });
                let mut stopped = |error| {
                    if let Some(check) = &mut entry {
                        *check.exit = Some(mir::EntryExit::Failed {
                            block: block_id,
                            position: index,
                        });
                    }
                    error
                };
                if rejected {
                    return Err(stopped(Halt::Rejected));
                }
                if let InstructionKind::Call {
                    callee,
                    signature,
                    arguments,
                    result,
                    ..
                } = &body.instructions[id].kind
                {
                    self.frame_mut().next = index + 1;
                    let result = result.as_ref().map(|(place, _)| place);
                    self.call(id, *callee, *signature, result, arguments)?;
                    continue 'frames;
                }
                if let Some(value) = self.run_instruction(body, id).map_err(stopped)? {
                    self.set_value(id, value);
                }
            }
            let span = || match block.terminator {
                Terminator::Branch { span, .. }
                | Terminator::Return { span, .. }
                | Terminator::Panic { span, .. }
                | Terminator::FallOff(span) => span,
                Terminator::Jump(_) => body.blocks.span(block_id),
            };
            self.count_steps(1)
                .map_err(|message| self.fail(message, span()))?;
            let next = match &block.terminator {
                &Terminator::Jump(target) => target,
                &Terminator::Branch {
                    condition,
                    then,
                    otherwise,
                    ..
                } => match self.operand(condition) {
                    0 => otherwise,
                    _ => then,
                },
                &Terminator::Return { value, .. } => {
                    if let Some(check) = entry {
                        *check.exit = Some(mir::EntryExit::Returned(block_id));
                    }
                    let value = value.map(|value| self.operand(value));
                    match self.finish_call(value) {
                        Some(returned) => return Ok((returned, span())),
                        None => continue,
                    }
                }
                Terminator::Panic { message, .. } => {
                    return Err(self.fail(String::from_utf8_lossy(message), span()));
                }
                &Terminator::FallOff(_) => match self.finish_call(None) {
                    Some(returned) => return Ok((returned, span())),
                    None => continue,
                },
            };
            let frame = self.frame_mut();
            frame.block = next;
            frame.next = 0;
        }
    }

    /// Calls `callee`, of the signature `signature` of the running body,
    /// for its instruction `id`, writing a result kept in memory to
    /// `result`.
    fn call(
        &mut self,
        id: Id<Instruction>,
        callee: Callee,
        signature: u32,
        result: Option<&Place>,
        arguments: &[Operand],
    ) -> Result<(), Halt> {
        let called = match callee {
            Callee::Function(copy) => match self.called(copy) {
                Some(called) => called,
                None if self.memory.is_constant() => return Err(self.missing_body(copy, id)),
                None => return self.call_outside(id, copy, signature, arguments),
            },
            Callee::Pointer(pointer) => self
                .function_at(pointer, signature)
                .ok_or_else(|| self.fail(INVALID_ACCESS, self.span_of(id)))?,
        };
        let frame = self.frame();
        let end = frame.start + frame.called.size;
        // Its address is the hidden first argument (`Root::Result`).
        let result_at = match result {
            Some(place) => Some(self.address(place, id)?),
            None => None,
        };
        let first_register = self.registers.len();
        self.registers.extend(result_at.map(u128::from));
        if !self.argument_sources.is_empty() {
            self.argument_sources.resize(self.registers.len(), None);
        }
        for &argument in arguments {
            if !self.argument_sources.is_empty() {
                let source = self.take_argument_source(argument);
                self.argument_sources.push(source);
            }
            let register = self.operand(argument);
            self.registers.push(register);
        }
        self.push_frame(called, Some(id), end, first_register)
            .map_err(|message| self.fail(message, self.span_of(id)))
    }

    /// A raw pointer can overwrite a method table, so check both the
    /// function address and the call signature before using the body.
    fn function_at(&mut self, pointer: Operand, signature: u32) -> Option<Rc<Called>> {
        let address = self.operand(pointer) as u64;
        let offset = address.checked_sub(FUNCTIONS_START)?;
        if !offset.is_multiple_of(FUNCTION_STRIDE) {
            return None;
        }
        let function = *self.functions.get((offset / FUNCTION_STRIDE) as usize)?;
        let called = self.called(function)?;
        let expected = &self.frame().called.body.signatures[signature as usize];
        fits(expected, &called.body.signature).then_some(called)
    }

    /// Ends the running call with `value`, and gives what it returned if
    /// it was the first.
    fn finish_call(&mut self, value: Option<u128>) -> Option<Option<u128>> {
        let frame = self.frames.pop().expect("a run has a frame");
        let first_register = self.first_register;
        self.first_register = frame.caller_first_register;
        self.first_value = frame.caller_first_value;
        // The first call's memory stays: a constant may refer to it.
        let Some(result) = frame.result else {
            return Some(value);
        };
        for start in frame.slots.iter().flatten() {
            self.memory.close_block(start.get());
        }
        self.memory.leave_call(frame.start);
        self.registers.truncate(first_register);
        self.argument_sources.truncate(first_register);
        if let Some(mut value) = value {
            // A wide value moves to the caller's register, as the callee's
            // index may be taken by the next call.
            if let Some(Passing::Register { class, .. }) = frame.called.body.signature.result
                && let Class::Wide(_) = class
            {
                let limbs = self.wides[value as usize].clone();
                let wide = RegisterValue::Wide(Cow::Owned(limbs));
                value = self.hold(self.first_value + result.index(), wide);
            }
            self.set_value(result, value);
        }
        None
    }

    fn set_value(&mut self, id: Id<Instruction>, value: u128) {
        let at = self.first_value + id.index();
        self.registers[at] = value;
    }

    /// The register `operand` gives. A constant is never of the class
    /// `Wide`: lowering loads a wide one from read-only data.
    fn operand(&self, operand: Operand) -> u128 {
        match operand {
            Operand::Value(id) => self.registers[self.first_value + id.index()],
            Operand::Constant { bits, .. } => constant_value(bits),
            Operand::Parameter(index) => self.registers[self.parameter_register(index)],
            Operand::Global(index) => u128::from(self.frame().called.globals[index as usize]),
        }
    }

    /// An argument reaches its slot through a parameter or a store in the caller.
    fn take_argument_source(&mut self, operand: Operand) -> Option<Id<Slot>> {
        if self.argument_sources.is_empty() {
            return None;
        }
        let register = match operand {
            Operand::Value(id) => self.first_value + id.index(),
            Operand::Parameter(index) => self.parameter_register(index),
            Operand::Constant { .. } | Operand::Global(_) => return None,
        };
        self.argument_sources[register].take()
    }

    /// A parameter follows the result address, if one was passed.
    fn parameter_register(&self, index: u32) -> usize {
        let hidden = self.frame().called.body.signature.hidden_parameters() as usize;
        self.first_register + hidden + index as usize
    }

    fn is_capture(&self, slot: Id<Slot>) -> bool {
        slot.index() < self.captures.count && self.frames.len() == 1
    }

    /// Where `slot` of the running call is. In a constant's run it gets a
    /// new block each time it starts, so an address of the last one, from
    /// an earlier pass of a loop, cannot reach this one.
    fn slot_address(&mut self, slot: Id<Slot>, id: Id<Instruction>) -> Result<u64, Halt> {
        let index = slot.index();
        if self.is_capture(slot) {
            return Err(Halt::Failed(Failure::RuntimeVariable { index }));
        }
        let frame = self.frame();
        if let Some(parameter) = frame.called.body.parameter_in_memory(slot) {
            return Ok(self.operand(Operand::Parameter(parameter)) as u64);
        }
        if !self.memory.is_constant() {
            return Ok(frame.start + frame.called.slots[index]);
        }
        if let Some(started) = frame.slots[index] {
            return Ok(started.get());
        }
        let size = frame.called.body.slots[slot].size;
        let Some(start) = self.memory.open_block(size) else {
            return Err(self.fail(OUT_OF_STACK, self.span_of(id)));
        };
        let started = NonZeroU64::new(start).expect("a block starts above the null address");
        self.frame_mut().slots[index] = Some(started);
        Ok(start)
    }

    /// Extract an owned payload: what an address points to, not the address,
    /// becomes part of the constant.
    fn constant_of(
        &self,
        shape: &ConstantShape,
        location: ConstantLocation<'_>,
        remaining: &mut usize,
    ) -> Result<constant::Value, &'static str> {
        let pointer = self.target.pointer_bytes();
        let text = match shape {
            ConstantShape::Bool => {
                return Ok(constant::Value::Bool(
                    location.bits(Class::I8, pointer)? != 0,
                ));
            }
            ConstantShape::Integer(width) => {
                let limbs = match location {
                    ConstantLocation::Memory(bytes) => {
                        let size = width.div_ceil(8) as usize;
                        Limbs::from_le_bytes(*width, bytes.get(..size).ok_or(INVALID_ACCESS)?)
                    }
                    ConstantLocation::Register(bits)
                        if matches!(Class::integer(*width), Class::Wide(_)) =>
                    {
                        self.wides[bits as usize].clone()
                    }
                    ConstantLocation::Register(bits) => {
                        RegisterValue::Narrow(bits).limbs(*width).into_owned()
                    }
                };
                return Ok(constant::Value::Integer(limbs));
            }
            ConstantShape::Float(class) => {
                let bits = location.bits(*class, pointer)?;
                return Ok(constant::Value::Float(
                    operations::float_value(*class, bits).to_bits(),
                ));
            }
            ConstantShape::RawPointer => {
                return if location.bits(Class::Pointer, pointer)? == 0 {
                    Ok(constant::Value::Null)
                } else {
                    Err(ADDRESS_NOT_KNOWN)
                };
            }
            ConstantShape::CString => {
                let address = location.bits(Class::Pointer, pointer)? as u64;
                let text = self.memory.c_text(address).ok_or(INVALID_ACCESS)?;
                // The terminator must be in the same live block as the text.
                self.memory
                    .bytes(address, text.len() as u64 + 1)
                    .map_err(|_| INVALID_ACCESS)?;
                text
            }
            ConstantShape::Str => {
                let address = location.bits(Class::Pointer, pointer)? as u64;
                let length = location.offset(pointer)?.bits(Class::Pointer, pointer)? as u64;
                self.memory
                    .bytes(address, length)
                    .map_err(|_| INVALID_ACCESS)?
            }
            ConstantShape::Array {
                length,
                stride,
                element,
            } => return self.constant_elements(element, *length, *stride, location, remaining),
            ConstantShape::Reference { target, size } => {
                let address = location.bits(Class::Pointer, pointer)? as u64;
                let pointed = self
                    .memory
                    .bytes(address, *size)
                    .map_err(|_| INVALID_ACCESS)?;
                let pointed = ConstantLocation::Memory(pointed);
                let value = self.constant_of(target, pointed, remaining)?;
                return Ok(constant::Value::Reference(value.into()));
            }
            ConstantShape::Slice { element, stride } => {
                let address = location.bits(Class::Pointer, pointer)? as u64;
                let length = location.offset(pointer)?.bits(Class::Pointer, pointer)? as u64;
                *remaining -= element
                    .elements_cost(length, constant::MAX_AGGREGATE_DEPTH, *remaining)
                    .ok_or(AGGREGATE_LIMIT)?;
                let size = length.checked_mul(*stride).ok_or(INVALID_ACCESS)?;
                let elements = self
                    .memory
                    .bytes(address, size)
                    .map_err(|_| INVALID_ACCESS)?;
                let elements = ConstantLocation::Memory(elements);
                let value =
                    self.constant_elements(element, length, *stride, elements, remaining)?;
                return Ok(constant::Value::Reference(value.into()));
            }
            ConstantShape::Record(fields) => {
                let mut values = Vec::with_capacity(fields.len());
                for (offset, field) in fields.iter() {
                    values.push(self.constant_of(field, location.offset(*offset)?, remaining)?);
                }
                return Ok(constant::Value::Aggregate(values.into()));
            }
            ConstantShape::Variants {
                tag,
                payload_offset,
                payloads,
            } => {
                let tag = self.constant_of(&ConstantShape::Integer(*tag), location, remaining)?;
                let constant::Value::Integer(case) = &tag else {
                    unreachable!("a tag is read as an integer")
                };
                let case = bigint::to_u64(64, false, case).ok_or(INVALID_ACCESS)?;
                let payload = usize::try_from(case)
                    .ok()
                    .and_then(|case| payloads.get(case));
                let mut values = vec![tag];
                if let Some(payload) = payload.ok_or(INVALID_ACCESS)? {
                    let at = location.offset(*payload_offset)?;
                    values.push(self.constant_of(payload, at, remaining)?);
                }
                return Ok(constant::Value::Aggregate(values.into()));
            }
        };
        *remaining = remaining.checked_sub(text.len()).ok_or(AGGREGATE_LIMIT)?;
        Ok(constant::Value::Bytes(text.into()))
    }

    /// The `length` values of the shape `element`, `stride` bytes apart, from
    /// `location` on (`constant_of`).
    fn constant_elements(
        &self,
        element: &ConstantShape,
        length: u64,
        stride: u64,
        location: ConstantLocation<'_>,
        remaining: &mut usize,
    ) -> Result<constant::Value, &'static str> {
        let count = usize::try_from(length).expect("elements_cost checked the count");
        let mut values = Vec::with_capacity(count);
        for index in 0..length {
            let offset = index.checked_mul(stride).ok_or(INVALID_ACCESS)?;
            values.push(self.constant_of(element, location.offset(offset)?, remaining)?);
        }
        Ok(constant::Value::Aggregate(values.into()))
    }
}

/// Whether a call of the signature `called` fits a body of the signature
/// `body`: the same registers in and out, a value kept in memory passed as
/// its address. A method's receiver is an address at the call, as the
/// value behind it differs by implementation, and the value itself in the
/// body of one that takes `self` whole.
fn fits(called: &Signature, body: &Signature) -> bool {
    let class = |passing: &Passing| passing.register_class();
    let parameters = called.parameters.iter().map(class);
    called.hidden_parameters() == body.hidden_parameters()
        && called.result.as_ref().map(class) == body.result.as_ref().map(class)
        && parameters.eq(body.parameters.iter().map(class))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ids::ConstArguments;
    use ids::ModuleId;
    use mir::Root;
    use mir::Step;

    fn returning(
        declaration: DefId,
        size: u64,
        kinds: impl IntoIterator<Item = InstructionKind>,
        span: Span,
    ) -> Body {
        let mut body = Body {
            declaration,
            blocks: Default::default(),
            instructions: Default::default(),
            slots: Default::default(),
            signature: Signature {
                parameters: Box::default(),
                result: Some(Passing::Memory { size, align: 16 }),
                c: None,
                origins: Box::default(),
            },
            returned: None,
            debug_scopes: Default::default(),
            result_debug_type: None,
            globals: Vec::new(),
            signatures: Vec::new(),
            lists: Default::default(),
        };
        let debug_scope = Id::from_index(0);
        let entries: Vec<_> = kinds
            .into_iter()
            .map(|kind| {
                body.instructions
                    .push(
                        Instruction {
                            kind,
                            debug_scope,
                            deferred_read: false,
                        },
                        span,
                    )
                    .into()
            })
            .collect();
        body.blocks.push(
            Block {
                instructions: body.lists.add(&entries),
                terminator: Terminator::Return { value: None, span },
                debug_scope,
            },
            Span::new(0, 0),
        );
        body
    }

    #[test]
    fn extracts_nested_results_from_mir_on_both_pointer_widths() {
        let module = ModuleId::from_index(0);
        let function = DefId { module, index: 0 };
        let callee = DeclarationCopy {
            definition: DefId { module, index: 1 },
            arguments: ConstArguments::NONE,
        };
        let returned_at = Span::new(10, 16);
        let result = Place {
            root: Root::Result,
            steps: Box::default(),
        };
        let store = |offset, class, value| InstructionKind::Store {
            class,
            place: result.clone().then(Step::Offset(offset)),
            value,
            holds_loans: false,
        };
        for target in ["i686-linux", "x86_64-linux"] {
            let target = Machine::named(target).unwrap();
            let mut called = returning(
                callee.definition,
                96,
                [
                    store(0, Class::I8, Operand::Parameter(0)),
                    store(
                        4,
                        Class::F32,
                        Operand::integer(Class::F32, u64::from((-0.0f32).to_bits())),
                    ),
                    store(
                        12,
                        Class::F32,
                        Operand::integer(Class::F32, u64::from(1.5f32.to_bits())),
                    ),
                    store(16, Class::I8, Operand::integer(Class::I8, 1)),
                    InstructionKind::Copy {
                        to: result.clone().then(Step::Offset(32)),
                        from: Place {
                            root: Root::At(Operand::Global(0)),
                            steps: Box::default(),
                        },
                        size: 18,
                        holds_loans: false,
                    },
                    store(64, Class::Pointer, Operand::Global(1)),
                    store(
                        64 + target.pointer_bytes(),
                        Class::integer(target.pointer_bits),
                        Operand::integer(Class::integer(target.pointer_bits), 3),
                    ),
                    store(80, Class::Pointer, Operand::Global(2)),
                ],
                Span::new(20, 26),
            );
            called.signature.parameters = Box::new([Passing::Register {
                class: Class::I8,
                signed: false,
            }]);
            called.globals = vec![
                Global::Bytes([0xff; 18].into()),
                Global::Bytes(b"a\0b".as_slice().into()),
                Global::Bytes(b"c\0more".as_slice().into()),
            ];
            let mut entry = returning(
                function,
                96,
                [InstructionKind::Call {
                    callee: Callee::Function(callee),
                    signature: 0,
                    may_store_loan: false,
                    arguments: Box::new([Operand::integer(Class::I8, 1)]),
                    result: Some((result.clone(), 96)),
                }],
                returned_at,
            );
            entry.signatures.push(called.signature.clone());
            let entry_body = Arc::new(entry);
            let callee_body = Arc::new(called);
            let run = |shape: &ConstantShape| {
                run_function(
                    &entry_body,
                    shape,
                    Captures::default(),
                    target,
                    &mut |copy| (copy == callee).then(|| Arc::clone(&callee_body)),
                    None,
                )
            };
            let shape = ConstantShape::Record(Box::new([
                (0, ConstantShape::Bool),
                (
                    4,
                    ConstantShape::Array {
                        length: 2,
                        stride: 8,
                        element: Box::new(ConstantShape::Record(Box::new([
                            (0, ConstantShape::Float(Class::F32)),
                            (4, ConstantShape::Bool),
                        ]))),
                    },
                ),
                (32, ConstantShape::Integer(137)),
                (64, ConstantShape::Str),
                (80, ConstantShape::CString),
                (88, ConstantShape::RawPointer),
            ]));
            assert_eq!(
                run(&shape).unwrap().map(|run| run.value),
                Some(constant::Value::Aggregate(
                    [
                        constant::Value::Bool(true),
                        constant::Value::Aggregate(
                            [
                                constant::Value::Aggregate(
                                    [
                                        constant::Value::Float((-0.0f64).to_bits()),
                                        constant::Value::Bool(false)
                                    ]
                                    .into()
                                ),
                                constant::Value::Aggregate(
                                    [
                                        constant::Value::Float(1.5f64.to_bits()),
                                        constant::Value::Bool(true)
                                    ]
                                    .into()
                                ),
                            ]
                            .into()
                        ),
                        constant::Value::Integer(Limbs::new(137, &[u64::MAX, u64::MAX, 511])),
                        constant::Value::Bytes(b"a\0b".as_slice().into()),
                        constant::Value::Bytes(b"c".as_slice().into()),
                        constant::Value::Null,
                    ]
                    .into()
                ))
            );

            for (offset, field, expected) in [
                (80, ConstantShape::RawPointer, ADDRESS_NOT_KNOWN),
                (88, ConstantShape::Str, INVALID_ACCESS),
                (u64::MAX, ConstantShape::Bool, INVALID_ACCESS),
                (
                    64,
                    ConstantShape::Record(Box::new([
                        (0, ConstantShape::Str),
                        (
                            0,
                            ConstantShape::Array {
                                length: (constant::AGGREGATE_BUDGET
                                    / constant::AGGREGATE_VALUE_COST
                                    - 4) as u64,
                                stride: 0,
                                element: Box::new(ConstantShape::Record(Box::default())),
                            },
                        ),
                    ])),
                    AGGREGATE_LIMIT,
                ),
            ] {
                let shape =
                    ConstantShape::Record(Box::new([(0, ConstantShape::Bool), (offset, field)]));
                assert!(
                    matches!(run(&shape), Err(Failure::Stopped { message, function: failed, span })
                    if message == expected && failed == function && span == returned_at),
                    "{shape:?}"
                );
            }
        }
    }

    #[test]
    fn locating_a_capture_succeeds_until_its_value_is_read() {
        let module = ModuleId::from_index(0);
        let function = DefId { module, index: 0 };
        let callee = DeclarationCopy {
            definition: DefId { module, index: 1 },
            arguments: ConstArguments::NONE,
        };
        let target = Machine::named("x86_64-linux").unwrap();
        let span = Span::new(0, 1);
        let debug_scope = Id::from_index(0);
        let slot = Slot {
            size: 1,
            align: 1,
            holders: Box::default(),
            debug_type: None,
            debug_scope,
            mutable: false,
            initialized: true,
            name: None,
        };
        let passing = Passing::Register {
            class: Class::I8,
            signed: false,
        };
        let index = Id::from_index(0);
        let load = InstructionKind::Load {
            class: Class::I8,
            place: Place::whole(index),
        };
        let ret = |value| Terminator::Return {
            value: Some(value),
            span,
        };
        let block = Id::from_index(0);
        let mut guard = returning(
            callee.definition,
            0,
            [
                InstructionKind::Store {
                    class: Class::I8,
                    place: Place::whole(index),
                    value: Operand::Parameter(0),
                    holds_loans: false,
                },
                load.clone(),
            ],
            span,
        );
        guard.slots.push(slot.clone(), span);
        guard.signature.parameters = Box::new([passing]);
        guard.signature.result = Some(passing);
        guard.blocks[block].terminator = ret(Operand::Value(
            guard.lists.get(guard.blocks[block].instructions, 1),
        ));

        let guard_body = Arc::new(guard);
        for flag in [0, 1] {
            let mut entry = returning(
                function,
                0,
                [
                    InstructionKind::Call {
                        callee: Callee::Function(callee),
                        signature: 0,
                        may_store_loan: false,
                        arguments: Box::new([Operand::integer(Class::I8, flag)]),
                        result: None,
                    },
                    load.clone(),
                    InstructionKind::Locate(Place::whole(index)),
                ],
                span,
            );
            // Large captures must not reserve frame space on either path.
            entry.slots.push(
                Slot {
                    size: 1 << 30,
                    ..slot.clone()
                },
                span,
            );
            entry.signature.result = Some(passing);
            entry.signatures.push(guard_body.signature.clone());
            let list = entry.blocks[block].instructions;
            let condition = entry.lists.get(list, 0);
            let capture = entry.lists.get(list, 1);
            let locate = entry.lists.get(list, 2);
            let then = entry.blocks.push(
                Block {
                    instructions: entry.lists.add(&[capture.into()]),
                    terminator: ret(Operand::Value(capture)),
                    debug_scope,
                },
                span,
            );
            let otherwise = entry.blocks.push(
                Block {
                    instructions: arena::List::EMPTY,
                    terminator: ret(Operand::integer(Class::I8, 0)),
                    debug_scope,
                },
                span,
            );
            entry.blocks[block].instructions = entry.lists.add(&[locate.into(), condition.into()]);
            entry.blocks[block].terminator = Terminator::Branch {
                condition: Operand::Value(condition),
                span,
                then,
                otherwise,
            };
            let outcome = run_function(
                &Arc::new(entry),
                &ConstantShape::Bool,
                Captures::new(1, &|_, _, bytes| bytes.fill(true)),
                target,
                &mut |copy| (copy == callee).then(|| Arc::clone(&guard_body)),
                None,
            );
            if flag == 0 {
                let result = outcome.unwrap().unwrap();
                assert_eq!(result.value, constant::Value::Bool(false));
                assert_eq!(result.capture_uses, [(0, span, mir::CaptureUse::Locate)]);
            } else {
                assert!(
                    matches!(outcome, Err(Failure::RuntimeVariable { index: 0 })),
                    "{outcome:?}"
                );
            }
        }
    }

    #[test]
    fn bounds_zero_size_expansion_and_depth() {
        let module = ModuleId::from_index(0);
        let function = DefId { module, index: 0 };
        let span = Span::new(10, 16);
        let body = Arc::new(returning(function, 0, [], span));
        let target = Machine::named("x86_64-linux").unwrap();
        let run = |shape: &ConstantShape| {
            run_function(
                &body,
                shape,
                Captures::default(),
                target,
                &mut |_| None,
                None,
            )
        };
        let array = |length, element| ConstantShape::Array {
            length,
            stride: 0,
            element: Box::new(element),
        };
        let empty = || ConstantShape::Record(Box::default());
        let mut deepest = empty();
        for _ in 1..constant::MAX_AGGREGATE_DEPTH {
            deepest = array(1, deepest);
        }
        assert!(matches!(
            run(&deepest).map(|value| value.map(|run| run.value)),
            Ok(Some(constant::Value::Aggregate(_)))
        ));
        assert_eq!(
            run(&array(0, ConstantShape::RawPointer))
                .unwrap()
                .map(|run| run.value),
            Some(constant::Value::Aggregate([].into()))
        );
        let full = array(
            (constant::AGGREGATE_BUDGET / constant::AGGREGATE_VALUE_COST) as u64,
            empty(),
        );
        for shape in [array(1, deepest), array(2, full)] {
            assert!(
                matches!(run(&shape), Err(Failure::Stopped { message, .. }) if message == AGGREGATE_LIMIT)
            );
        }
    }
}
