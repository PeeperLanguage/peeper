//! Path checks: errors that depend on which paths execution can take through
//! one function. Type checking looks at each expression on its own; whether a
//! value is returned, or a variable set, depends on the route taken to a line,
//! and only the MIR's graph of blocks shows every route.
//!
//! What they check, each over one function's MIR:
//!
//! - `missing_return::report_missing_return` (T0017): a function with a
//!   result whose closing `}` can be reached, and so ends without returning
//!   a value. The error names how each path gets there: a branch side, or a
//!   nested block that ends.
//! - `variable_state::report_variable_state_errors` (T0039, T0034, T0035 and
//!   T0007): a variable used where some path left it unset or moved it, a
//!   value moved out of what holds it, and a variable without `mut` assigned
//!   where some path already set it. This is what lets `let x: i32;` be set
//!   once later.
//! - `loans::Analysis::check_function` and `Analysis::settle`
//!   for the bodies that wait for a callee's check (T0037, T0036, T0016,
//!   T0007 and T0043): a place used in a way that a reference still in use
//!   forbids, a variable whose scope ends while a reference to it is still
//!   in use, a reference returned or stored where it outlives what it
//!   borrowed, and a store the check cannot follow yet.
//! - `returned_addresses::report_returned_addresses` (T0036): an address
//!   of the function's own storage, taken with `@`, in what it returns,
//!   however it got there.
//! - `unreachable::warn_unreachable_code` (W0001, a warning): code no path
//!   reaches, such as code after a `return`.
//!
//! How they work: they only read the graph. A block's terminator gives the
//! edges out of it (`Terminator::targets`), and `predecessors` the edges in.
//! Whether a block can be reached is found from the entry. The variable state
//! and loan checks are dataflow: they carry facts along the edges
//! until nothing changes, which also works once loops add edges back.
//!
//! What they do not do:
//!
//! - No type, name or operator rules, and no constant folding: the checker did
//!   those while building THIR. When a constant still needs borrow effects
//!   from a broken body, only the loan check sees its complete operations.
//! - No changes to the MIR, and no fixes: they only report.
//! - No branch evaluation. Functions keep both sides of every branch.
//!   For a constant expression the interpreter supplies the executed path.
//! - No errors from blocks that cannot be reached: the unreachable-code
//!   check warns about them once, and the other checks skip them.
//! - No warning that a condition is always true or false: `if DEBUG` with a
//!   constant `DEBUG` is how code is switched on and off, and Go, Rust and Zig
//!   do not warn there either (decided by the owner, 2026-10-17).
//! - No building of the MIR: the `lower` crate does that, and these checks run
//!   after it, called by the compile's session (`compile::session`).

use std::marker::PhantomData;

use arena::Id;
use diagnostics::Diagnostic;

pub mod loans;
pub mod missing_return;
mod places;
pub mod returned_addresses;
pub mod unreachable;
pub mod variable_state;

/// A recursive callee needs the enclosing body before it can tell us
/// which references it keeps. Save one visit per nonempty block until then.
pub struct ConstantPath {
    blocks: Vec<Id<mir::Block>>,
    /// A callee can halt partway through the block without an entry exit.
    last_block_len: usize,
    exit: Option<mir::EntryExit>,
    /// Stopping on an unset read does not rule out an earlier borrow conflict.
    read_errors: Vec<Diagnostic>,
}

/// Check variables as the interpreter runs. With complete callee summaries,
/// check loans immediately and keep only the instructions that matter.
/// Otherwise the executed prefix needs checking even when the run failed.
pub fn check_constant<T, E>(
    body: &mir::Body,
    analysis: Option<&loans::Analysis>,
    pointer_bytes: u64,
    diagnostics: &mut Vec<Diagnostic>,
    run: impl FnOnce(Option<mir::EntryCheck<'_>>) -> Result<Option<T>, E>,
) -> (Result<Option<T>, E>, Option<ConstantPath>) {
    let first = diagnostics.len();
    let failed = |errors: &[Diagnostic]| errors[first..].iter().any(Diagnostic::is_error);
    let mut watched = if analysis.is_none() {
        vec![true; body.instructions.len()]
    } else {
        Vec::new()
    };
    let mut variables = variable_state::constant(body, diagnostics, &mut watched);
    let summary = |callee| analysis.and_then(|ready| ready.summary(callee));
    let loans = if analysis.is_some() {
        loans::Loans::constant(body, pointer_bytes, &summary, diagnostics, &mut watched)
    } else {
        None
    };
    if failed(diagnostics) {
        return (Ok(None), None);
    }
    if variables.is_none() && loans.is_none() && analysis.is_some() {
        return (run(None), None);
    }
    let mut path = Vec::new();
    let mut blocks = Vec::new();
    let mut last_block_len = 0;
    let mut exit = None;
    let result = run(Some(mir::EntryCheck {
        watched: &watched,
        visit: &mut |block, position, id| {
            if let Some(check) = &mut variables
                && !check(id, diagnostics)
            {
                return false;
            }
            if loans.is_some() {
                path.push(id);
            } else if analysis.is_none() {
                if position == 0 {
                    blocks.push(block);
                }
                last_block_len = position + 1;
            }
            true
        },
        exit: &mut exit,
    }));
    if let Some(mir::EntryExit::Failed { block, position }) = exit
        && failed(diagnostics)
        && let Some(check) = &mut variables
    {
        variable_state::check_other_reads(body, block, position, check, diagnostics);
    }
    if let Some(loans) = loans {
        loans.report_run(path, exit.take(), diagnostics);
    }
    let result = if failed(diagnostics) {
        Ok(None)
    } else {
        result
    };
    let pending = analysis.is_none().then(|| ConstantPath {
        blocks,
        last_block_len,
        exit,
        read_errors: diagnostics.split_off(first),
    });
    (result, pending)
}

/// A successful graph check covers all iterations without keeping history.
/// With one block, checking the executed instructions directly costs less.
fn proven_safe(body: &mir::Body, check: impl FnOnce(&mut Vec<Diagnostic>)) -> bool {
    if body.blocks.len() == 1 {
        return false;
    }
    let mut possible = Vec::new();
    check(&mut possible);
    possible.is_empty()
}

/// Facts carried along a function's edges until nothing changes, which also
/// works once loops add edges back: forward from the entry, or backward from
/// the blocks that leave the function. Gives the facts where each block is
/// entered in that direction (its start forward, its end backward), `None`
/// for a block never entered. `seeds` are the first blocks with their facts;
/// `edges` gives the blocks entered after one; `run` turns the facts where a
/// block is entered into those where it is left; `join` gives the facts
/// where paths meet.
fn dataflow<B, F: Clone + PartialEq, E: IntoIterator<Item = Id<B>>>(
    blocks: usize,
    seeds: impl IntoIterator<Item = (Id<B>, F)>,
    edges: impl Fn(Id<B>) -> E,
    run: impl Fn(Id<B>, &mut F),
    join: impl Fn(&F, &F) -> F,
) -> Vec<Option<F>> {
    let mut entered = vec![None; blocks];
    let mut pending = Vec::new();
    for (block, facts) in seeds {
        entered[block.index()] = Some(facts);
        pending.push(block);
    }
    while let Some(block) = pending.pop() {
        // Only successors need the outgoing facts. Diagnostics use the entry facts.
        let mut successors = edges(block).into_iter().peekable();
        if successors.peek().is_none() {
            continue;
        }
        let Some(mut facts) = entered[block.index()].clone() else {
            unreachable!("only entered blocks are pending")
        };
        run(block, &mut facts);
        for next in successors {
            let joined = match &entered[next.index()] {
                None => facts.clone(),
                Some(facts_there) => join(facts_there, &facts),
            };
            if entered[next.index()].as_ref() != Some(&joined) {
                entered[next.index()] = Some(joined);
                pending.push(next);
            }
        }
    }
    entered
}

/// Join two sorted sets using the same order that selected their members.
fn sorted_union<T: Copy + PartialEq>(
    a: &[T],
    b: &[T],
    compare: impl Fn(&T, &T) -> std::cmp::Ordering,
) -> Vec<T> {
    if a.is_empty() {
        return b.to_vec();
    }
    let mut union = a.to_vec();
    if !b.is_empty() && a != b {
        union.extend_from_slice(b);
        union.sort_unstable_by(compare);
        union.dedup();
    }
    union
}

/// The blocks that go straight to each block, by index: only those that
/// run, so a walk back from a block never enters code that never runs.
fn predecessors(body: &mir::Body) -> Vec<Vec<Id<mir::Block>>> {
    let reachable = body.reachable();
    predecessors_from(
        body,
        body.blocks.ids().filter(|from| reachable[from.index()]),
    )
}

/// Each incoming edge from the given reachable blocks.
fn predecessors_from(
    body: &mir::Body,
    blocks: impl Iterator<Item = Id<mir::Block>>,
) -> Vec<Vec<Id<mir::Block>>> {
    let mut predecessors = vec![Vec::new(); body.blocks.len()];
    for from in blocks {
        for target in body.blocks[from].terminator.targets() {
            predecessors[target.index()].push(from);
        }
    }
    predecessors
}

/// How a message names `slot`: by its name, or, for a hidden one, only as a
/// temporary, "a temporary value": its code may be long or take several
/// lines, and the labels show it.
fn slot_name(body: &mir::Body, slot: Id<mir::Slot>) -> String {
    match &body.slots[slot].name {
        Some(name) => format!("`{name}`"),
        None => "a temporary value".to_string(),
    }
}

/// A set of ids of `T`, one bit per id: only an `Id<T>` goes in, so ids of
/// different things, such as variables and loans, cannot be mixed up.
struct Bits<T> {
    words: Vec<u64>,
    kind: PhantomData<fn() -> T>,
}

// Derived impls would require T itself to be Clone and PartialEq.
impl<T> Clone for Bits<T> {
    fn clone(&self) -> Bits<T> {
        Bits {
            words: self.words.clone(),
            kind: PhantomData,
        }
    }
}
impl<T> PartialEq for Bits<T> {
    fn eq(&self, other: &Bits<T>) -> bool {
        self.words == other.words
    }
}

impl<T> Bits<T> {
    /// No id in it, for ids below `count`.
    fn new(count: usize) -> Bits<T> {
        Bits {
            words: vec![0; count.div_ceil(64)],
            kind: PhantomData,
        }
    }

    fn set(&mut self, id: Id<T>) {
        self.words[id.index() / 64] |= 1 << (id.index() % 64);
    }

    fn clear(&mut self, id: Id<T>) {
        self.words[id.index() / 64] &= !(1 << (id.index() % 64));
    }

    /// Sets `id` if it is not in the set, else clears it.
    fn toggle(&mut self, id: Id<T>) {
        self.words[id.index() / 64] ^= 1 << (id.index() % 64);
    }

    /// The ids in the set, in order.
    fn ids(&self) -> impl Iterator<Item = Id<T>> {
        self.words.iter().enumerate().flat_map(|(index, &word)| {
            let mut rest = word;
            std::iter::from_fn(move || {
                let bit = (rest != 0).then(|| rest.trailing_zeros() as usize)?;
                rest &= rest - 1; // clears that lowest bit
                Some(Id::from_index(index * 64 + bit))
            })
        })
    }

    fn has(&self, id: Id<T>) -> bool {
        self.words[id.index() / 64] >> (id.index() % 64) & 1 != 0
    }

    /// The set whose words are `op` of the two sets' words: `|` for the
    /// union, `&` for the ids in both.
    fn combine(&self, other: &Bits<T>, op: fn(u64, u64) -> u64) -> Bits<T> {
        let words = self.words.iter().zip(&other.words);
        Bits {
            words: words.map(|(&a, &b)| op(a, b)).collect(),
            kind: PhantomData,
        }
    }
}
