# The `flow` crate

> The crates have moved since this was written: the phases are now
> `crates/syntax/*` (the tree crate is `tree`), `crates/check`,
> `crates/model`, `crates/lower`, `crates/flow` and `crates/eval`.

The path checks: errors that depend on which routes execution can take
through one function. Source: `crates/flow/src/`: `lib.rs` (the shared
engine), `missing_return.rs`, `unreachable.rs`, `variable_state.rs`,
`returned_addresses.rs`, and `loans/` (`mod.rs`, `places.rs`, `holders.rs`,
`two_phase.rs`, `passes.rs`, `errors.rs`). Each check reads one function's
`mir::Body` and pushes `Diagnostic`s; the loan check also reads the
summaries of the functions it calls and gives the function's own
(`LoanSummary`).

## 1. Who calls it, what it gives

`Session::build` supplies each function's MIR to the five checks. The
loan pass decides which bodies can run now. `Session::settle_loans`
collects delayed diagnostics before constant evaluation and at module end.

For a constant, `Session::evaluate` asks `flow::check_constant` to check the
entry expression. The interpreter runs it once. If a graph check proves a
loop safe, flow can skip tracking that check during the run. Otherwise,
flow checks variable uses before each relevant instruction and keeps the
order of loan operations so it can see which references are used later.

For example, `if Off() { Take(item); } Take(item)` moves `item` once when
`Off()` returns false. This holds whether `item` is local to the constant or
comes from the enclosing function. That function still checks availability
at the first use and any uses after the constant. Called functions still
have to work on every path.

```mermaid
flowchart LR
    subgraph session["compile crate · Session::build"]
        lower["lower::lower_function → mir::Body"]
    end
    lower --> VS["variable_state::report_variable_state_errors<br/>T0039 T0034 T0035 T0007"]
    lower --> LO["loans::Analysis::check_function<br/>T0037 T0036 T0016 T0007 T0043"]
    lower --> UR["unreachable::warn_unreachable_code<br/>W0001"]
    lower --> MR["missing_return::report_missing_return<br/>T0017 at the closing brace"]
    lower --> RA["returned_addresses::report_returned_addresses<br/>T0036 for an address taken with @"]

    subgraph shared["lib.rs: shared by the checks"]
        DF["dataflow&lt;B, F, E&gt;<br/>(blocks, seeds, edges, run, join) → Vec&lt;Option&lt;F&gt;&gt;"]
        PR["predecessors(body) → Vec&lt;Vec&lt;Id&lt;Block&gt;&gt;&gt;"]
        BI["Bits&lt;T&gt;"]
    end
    VS --> DF & PR & BI
    LO --> DF & PR & BI
    MR --> PR
    RA --> DF
    VS & LO & UR & MR & RA --> D[("Vec&lt;Diagnostic&gt;")]
```

## 2. `lib.rs`, `missing_return.rs`, `unreachable.rs`: the engine and the two small checks

```mermaid
classDiagram
    class Bits~T~ {
        words: Vec~u64~
        kind: PhantomData~fn() -> T~
        new(count) Bits~T~
        set(id)
        clear(id)
        toggle(id)
        has(id) bool
        ids() Iterator~Id~T~~
        combine(other, op: fn(u64, u64) -> u64) Bits~T~
    }
    note for Bits~T~ "One bit per Id~T~. Clone and PartialEq are written\nby hand, so T needs neither (T is an empty enum)."
```

```mermaid
flowchart TD
    MR["report_missing_return<br/>signature.result is none? → stop"] --> F1["find the block ending in<br/>Terminator::FallOff(span)"]
    F1 --> R["body.reachable() → Vec&lt;bool&gt;<br/>(on mir::Body, shared with LLVM)"]
    F1 -->|end block reachable| MC["missing_return_causes(body, end, reachable)<br/>→ Vec&lt;(Span, &str)&gt;"]
    MC --> PR["predecessors(body)"]
    MC -->|walks back through empty blocks;<br/>labels each Branch side| OUT["one T0017 error,<br/>at most SHOWN_CAUSES = 3 labels"]

    UR["warn_unreachable_code"] --> R
    UR --> W["one W0001 per unreached run of code"]
```

`dataflow` is the engine behind both big checks. It takes:

- `seeds`: the first blocks and their facts;
- `edges`: the blocks that come next;
- `run`: how one block changes the facts;
- `join`: how facts merge where paths meet.

It repeats until nothing changes, so loops work too. Forward, the edges are
`Terminator::targets`; backward, they are `predecessors`.

### `returned_addresses.rs`: an address of the function's storage returned

Runs only on a body that takes an address (`@`). Forward `dataflow`; the
facts (`Facts`) are, for each pointer word kept in a slot and each register
giving a pointer, where it may point (`Target`: a slot, and the offset there
when known), kept apart by whether `@` or `&` made it (`Pointer`). References
are followed too, as `@r.*` points where `r` does, but only what `@` made is
reported: a returned reference is the loan check's, even beside a pointer in
the result. A store or copy
to one known spot replaces what is there; to several, adds to each; at an
unknown offset, forgets what the slot holds. A read at an unknown offset
gives nothing known. An offset is unknown at an index only the program knows
(unless the array has one element), after `rawptr + n`, and in an address
taken further in than what a pointer points to (`&s[1..]`, `@p.*.b`); so
exact offsets come only from `@` of a slot's own parts, the facts stay
finite, and loops settle. A call, or a write through a pointer to none
known, forgets what every slot a pointer reaches holds. Each block is then
run again: a target `@` made, in a value stored or copied into the result
kept in memory, or returned, is T0036, once per slot. The checker still refuses
`return @x` itself, for a generic no call copies.

## 3. `variable_state.rs`: unset, moved, assigned twice

```mermaid
classDiagram
    class Tracked {
        <<empty enum>>
        only named as Id~Tracked~
    }
    class Facts {
        always: Bits~Tracked~
        maybe: Bits~Tracked~
        moved: Bits~Tracked~
        parts: Vec~Id~Instruction~~
        new(count) Facts
        declare(followed, set: bool)
        step(body, id, tracked)
        join(other, body) Facts
    }
    Facts --> Bits : 3 sets
    Facts ..> AccessKind : step matches Write / Move / End
    Facts ..> PlaceRef : access.place.whole_slot()
    note for Facts "always: set on every path\nmaybe: set on some path\nmoved: whole slot missing on some path\nparts: outstanding moves from either path"
```

```mermaid
flowchart TD
    REP["report_variable_state_errors"] --> TS["tracked_slots<br/>Find unset or moved variables and their initial state"]
    CONST["variable_state::constant"] --> TS
    TS -->|no later use to check| STOP[Skip tracking]
    TS -->|move through a pointer or runtime index| PM["partial_move · T0035"]
    TS -->|function or proof over all paths| DF["Forward dataflow with Facts::step and Facts::join"]
    TS -->|constant requiring checks| RUN["Visit each executed use, including repeats"]
    DF --> WALK["Facts::check"]
    RUN --> WALK
    WALK -->|immutable variable already set| SA["second_assignment · T0007"]
    WALK -->|use after move| MS["Find whole moves and missing parts<br/>that affect this use"]
    MS --> MU["moved_use · T0034"]
    WALK -->|use, maybe unset| UU["unset_use · T0039"]
    WALK --> STEP["Facts::step, then the next line"]
```

`places::overlap` answers the same question for moves and loans. Could the
two accesses touch the same part? A write repairs a move only when it
definitely covers that part. Flow stores only the IDs of outstanding part
moves, so an array's declared length does not determine the size of this list.

## 4. `loans/`: the types

A loan is one `Borrow`, then two for each holder of a parameter: what the
caller passed in it, and what that points to holds (`ParameterLoan`). A
holder is a pointer that may hold loans: each slot's holders, then one per
instruction giving a pointer, then one for a result kept in memory, then one
per parameter holder for what stores through it put where it points.
`holders.rs` alone reads where each section starts; the other files ask
its lookups (`holder_of`, `holders_of_slot`, `value_holders`, ...).

The check of one body gives its `LoanSummary`: which parameter loans its
result may hold (`result`) and the stores it makes through its parameters
(`stores`). `loans::Analysis` keeps these summaries by concrete function
across modules. The session tells it whether a body can still arrive.
When one can, the caller waits. When none can, the check uses the
signature's origins. Before interpreting a constant, the session passes
the functions it reached to `Analysis::settle`. It uses `arena::graphs::groups`
to check complete groups in callee-first order. A group depending on an
active declaration stays queued. The interpreter still distinguishes
an executed cycle from an untaken call. At module end the same solver
finishes the remaining groups. A rejected function loses its executable MIR.

Which file holds what. `Loans` is defined in `mod.rs`, `Holders` in
`holders.rs`; each file adds the methods of its job in its own `impl` block.

| File | Holds |
| --- | --- |
| `mod.rs` | `Holder`, `Loan`, `ParameterHolder`, `ParameterLoan`, `ParameterStore`, `LoanSummary`, `Analysis`, `holder_ids`, `Loans`, `Path`, `report_graph`, `report_run` and the shared `Loans::report` |
| `places.rs` | `overlaps` compares borrowed places. `first_level` locates pointer storage. `selects_holder` excludes unrelated fields between possible elements. |
| `holders.rs` | `Holders`, its numbering (`Holders::new`, `holder_of`, `holders_of_slot` ... `lent`, `borrowed`), `place_holders` for possible accesses, `fixed_holders` for exact ones, `summary`, `argument_holder`, `kept_holders` (which argument loans a call keeps), `uses`, `defines`, `Held`, `Lent`, `Borrowed` |
| `two_phase.rs` | `Reservation`, `Holders::reserved_loans` |
| `passes.rs` | `lines_that_matter`, `stores_behind_pointers` (each store an instruction makes behind a pointer, its own or its callee's), `stored_through`, `step_held`, `step_write`, `keep_used`, `step_live`, `Loans::live_at_ends`, `Loans::held_at_starts` |
| `errors.rs` | `function_value_errors`, `Access`, `accesses`, `broken_loans`, `loan_error`, `activation_error`, `return_errors`, `check_stores`, `label_later_use`, `slot_name` |

```mermaid
classDiagram
    class Holders {
        body: &mir::Body
        pointer_bytes: u64
        summary_of: callee → Option~&LoanSummary~
        borrows: Vec~Id~Instruction~~
        holder_starts: Vec~usize~ (read only in holders.rs)
        borrows_through: Vec~Vec~Id~Instruction~~~
    }
    class Loans {
        holders: Holders
        reserved: Vec~Option~Reservation~~
        lines: Vec~Box~[Id~Instruction~]~~
    }
    class Held {
        pairs: Vec~(Id~Holder~, Id~Loan~)~
    }
    class Lent {
        <<enum>>
        Borrow(Borrowed)
        Parameter(ParameterLoan)
    }
    class Borrowed {
        instruction: Id~Instruction~
        place: PlaceRef
        size: Option~u64~
        mutable: bool
        words: &LoanWords
        own_slot() Option~Id~Slot~~
    }
    class HolderOf {
        <<enum>>
        Slot(slot, index)
        Value(Id~Instruction~)
        Result
        Pointee
    }
    class StoreBehindPointer {
        reached: Option~Reached~
        loans: Vec~Id~Loan~~
    }
    class Reached {
        holders: Vec~usize~
        parameters: Vec~ParameterHolder~
    }
    class LoanSummary {
        result: Box~[ParameterLoan]~
        stores: Box~[ParameterStore]~
    }
    class Reservation {
        call: Id~Instruction~
        carrier: Option~Id~Holder~~
    }

    Loans *-- Holders
    Loans o-- Reservation
    Holders ..> Held : steps change it
    Holders ..> Lent : lent(loan)
    Holders ..> HolderOf : holder_of(holder)
    Lent *-- Borrowed
    Holders ..> StoreBehindPointer : stores_behind_pointers(held, id)
    StoreBehindPointer *-- Reached
    Loans ..> LoanSummary : report gives it
```

## 5. `loans/`: how one check runs

Lowering marks the first instruction of each transfer in `Moved.first`.
For `let (item, n) = pair`, a test before the bindings stays independent.
The reads keep their own order because a loan can expire between parts.
For `y = x`, check the source before the write can replace a borrowed
pointer. Check the destination separately. At `Moved`, include any loans
still live on the moved place and report the conflicting origins together.

```mermaid
flowchart TD
    RLE["Analysis::check_function"] -->|ready| NOW["Analysis::check_now"]
    RLE -->|waiting for a callee| RWE["Analysis::settle"]
    CONST["Compile-time expression"] -->|reached functions| RWE
    END["Module end"] -->|all waiting functions| RWE
    RWE -->|complete groups| GROUP["Analysis::check_group<br/>Repeat cycles until summaries stabilize"]
    GROUP --> NOW
    CONST -->|after settlement| ENTRY["flow::check_constant"]
    NOW & ENTRY --> RB["Loans::new<br/>Find borrows and stores and check function values"]
    RB -->|no Borrow, no result holding a loan, no store behind a pointer| STOP[No loan walk]
    RB --> H["Holders::new: numbers holders and loans"]
    H --> RES["reserved_loans()<br/>which &mut loans wait for a call (two-phase)"]
    H --> LTM["lines_that_matter<br/>Keep instructions that affect loans"]
    RES & LTM --> L["Loans"]
    L -->|function or proof over all paths| GRAPH["report_graph"]
    GRAPH --> LIVE["live_at_ends then held_at_starts"]
    LIVE -->|one path per reachable block| REP["Loans::report"]
    L -->|constant requiring checks| RUN["report_run"]
    RUN -->|one path up to return or failure| REP
    REP --> P3["Check reached returns · T0036, T0016"]
    REP --> P4["Walk each path in order"]

    P4 --> ACT["activation_error: a reserved &mut taking hold at its call"]
    P4 --> ACC["accesses → broken_loans → loan_error (T0037)"]
    SH --> CS["check_stores (T0036, T0007, T0043) and the summary's stores"]
    P4 --> SH["step_held, then keep_used"]
    ACC & ACT --> LLU["label_later_use: where the broken loan's holder is next used"]
    SH --> SBP["stores_behind_pointers: compute the effects once from before the instruction"]
```
