# Semantic design: check, THIR, MIR, LLVM

> The crates have moved since this was written: the phases are now
> `crates/syntax/*` (the tree crate is `tree`), `crates/resolve`, `crates/check`,
> `crates/model`, `crates/lower`, `crates/flow` and `crates/eval`.

Status: PROPOSAL. Decided by the owner (2026-10-17): the points marked
**decided**. Open points are listed at the end.

This replaces the "Later phases" contract in `architecture.md` (work scheduled
per module, phase by phase).

## Goals

1. Constant evaluation now, compile-time code (comptime) later.
2. As few walks over each function body as possible.
3. One owner per fact: a fact computed once, stored once, read by everyone.

## What other compilers do

| Compiler | Constants | Compile-time code | Walks per body |
|---|---|---|---|
| Go (types2) | folded while type checking, exact values | none | check, IR, SSA |
| Odin | folded in the checker | none | check, LLVM |
| Zig | folded by Sema while it types | Sema runs comptime code in the same walk | AST to ZIR, ZIR to AIR, AIR to code |
| Rust | Miri interprets MIR | `const fn` runs on the callee's MIR, built on demand | HIR, typeck, THIR, MIR, LLVM |

Two lessons decide the shape. Folding constants inside the type-checking walk
costs nothing extra (Go, Odin, Zig). Running user code at compile time needs the
called function ready to run while its caller is being checked, so work must be
scheduled per declaration, on demand (Zig, Rust), not module by module.

## Decisions

- **decided** IRs: THIR (typed tree per body), MIR (control-flow graph per
  function), LLVM IR.
- **decided** Check builds THIR in one walk: names, types and constants
  together. There are no side tables over the AST.
- **decided** Simple constants are folded during that walk. Comptime runs
  in a MIR interpreter (Rust style). Both use the same value
  arithmetic in `eval`; see "Constant evaluation" for where each one stops.
- **decided** Scheduling is per declaration, on demand.
- **decided** LLVM IR is written as text and compiled by clang.
- **decided** The `model` crate owns the checked program's data: the THIR
  node types and the type model. The MIR and constant values are the `mir`
  crate's, the ids every phase shares (`ModuleId`, `DefId`) the `ids` crate's,
  and the target machines the `machine` crate's, so the phases after
  lowering never see a checked type. What each operation gives on constant values is
  `eval`'s (`eval::operations`; owner, 2026-10-26: "move them to eval");
  check's folder only reads a constant's type into it (`check::fold`), so
  nothing after lowering reads the checker's types. The crates that build them
  (`parser`, `check`, `lower` and later `llvm`) hold only logic. THIR and
  MIR keep their own node types: a tree and a graph have different shapes.
  Changed 2026-11-13: the syntax tree and the operator kinds left `model`
  for the `tree` crate (`crates/syntax/tree`), so the parser does not
  depend on `model`.
  (Until 2026-10-17 this was an `ir` crate, with the tree in `ast` and THIR in
  `thir`.)
- **decided** Order: this design first, then a thin program end to end, then one
  feature at a time through every layer.

## Pipeline and walks

```
project ──► modules (AST)            parse or reuse each tree
              │
check ────────┤ per declaration:     function type: walk its header once
              │                      body: 1 walk, AST -> THIR (+ constants)
              ▼
lower ────────┤ per function:        1 walk, THIR -> MIR
flow ─────────┤ per function:        path checks over MIR (init, move, borrow, return)
              ▼
llvm ─────────┘ per module:          collect symbols and copies, write .ll text -> clang
```

The checker folds constants while building THIR. A compile-time call can
request a callee's MIR early. The session keeps that MIR for later calls
and [output](#function-output). Flow checks can revisit blocks until the
facts they track stop changing.

## Crates

Selected dependencies, with arrows from each caller to the crates it uses.

```
browser ─► lsp ─► editor ─► compile
            └─────────────► compile
peeper ──► lsp, llvm, compile

compile ─► project ─► parser ─► tree
    │          └────► model ──► tree, mir
    ├────► check ───► tree, model, eval, resolve ─► model, ids
    ├────► lower ───► model, mir
    ├────► flow ────► mir
    └────► eval ────► mir, runtime_abi
llvm ───────────────► mir, runtime_abi
```

The parser builds the syntax tree in `tree`. The checker writes signatures
and THIR in `model`. Lowering translates checked types and operations into
the MIR that flow, LLVM and the interpreter read.

| crate | owns |
|---|---|
| `tree` | the syntax tree (`ast`) and operator kinds (`operators`: `BinaryOp`, `UnaryOp`, `Precedence`) |
| `model` | declarations, THIR, interned types and their layout and conversion rules |
| `mir` | control flow graphs, constants, instruction operands and storage accesses |
| `flow` | path checks over MIR, including initialization, moves and loans |
| `ids` | the ids every phase shares: `ModuleId`, `DefId`, `ConstArguments`, `DeclarationCopy` |
| `machine` | the machines a program is checked and built for |
| `resolve` | module and type lookup, prelude fallback, visibility and name enumeration |
| `check` | lexical scopes, type parameters, diagnostics, building THIR, writing signatures, the declaration tables (`Tables`); folding operators and `as` on constants (`fold`: `binary`, `unary`, `convert`, `known_trap`) |
| `eval` | what each MIR operation gives on register values (`operations`), which folding computes with; the MIR interpreter (`interpreter::run_function` for a constant's call, `interpreter::program::run` for a whole program) |
| `runtime_abi` | what a running program does as seen from outside, shared by `llvm` and `eval`: streams and the exit code, runtime function names, panic messages, number text. The two `runtime/` files the runtime library needs too are read from there by `#[path]`, as that library is built with no crates |
| `lower` | lowering from THIR; the MIR operation of each operator and `as` (`arithmetic`) |
| `llvm` | LLVM text for a module; running clang and the linker |
| `compile` | schedules checking, lowering, flow, reuse and output per declaration and concrete copy |

During loading, [module_names](../crates/driver/project/src/names.rs)
indexes each module's declarations. The [loaded module](../crates/model/src/program.rs)
keeps that index with its syntax tree. The [checker](../crates/check/src/core/scope.rs)
handles names in the current frame and uses the [resolver](../crates/resolve/src/lib.rs)
for imports, module declarations, type members and exported prelude names.
A resolved name is a `model::thir::Symbol`.

[Tables](../crates/check/src/lib.rs) holds the type table and a `ModuleChecks`
entry per `ModuleId`. Within each module, [reuse](../crates/driver/compile/src/incremental/reuse.rs)
validates saved results against what each check read. See [reuse between
compiles](#reuse-between-compiles-and-the-language-server).

The typed arenas `Arena`, `Id` and `List` live in one small crate (`crates/base/arena`)
used by the syntax tree, THIR and MIR. The `Node` trait is generic over the
container that holds the arenas (`trait Node { type Container; fn arena(c: &mut
Self::Container) -> &mut Arena<Self>; }`), and the `nodes!` macro takes the
container's name (`nodes!(Tree; Expr => exprs, ...)`). The syntax tree, a THIR
body and a MIR body each list their arenas once with it.

## The `model` crate's semantic data

- **Types.** `TypeId(u32)` names an interned type: integers and floats by width
  and sign, `bool`, `char`, strings, references, pointers, optionals, arrays,
  slices and function types. Structs, enums, interfaces and distinct types
  get their identity from the declaration and any type arguments. An alias
  keeps its spelling for diagnostics. `Types::identity` follows the alias
  to its declared type. Indexing `types[id]` gives the operations and
  `types.representation(id)` gives the layout of the underlying value.
- **Signatures.** What check learns from a declaration's header: a function's
  parameter and result types, a struct's fields, an enum's variants and payloads,
  an interface's methods. The checker and lowering read these signatures.
- **Definition ids.** `DefId { module, index }` pairs a module ID with a
  declaration slot. Both can survive edits that change source order.
- **Constants.** A constant value is an integer of any width (1 to 2^23 bits,
  held as 64-bit limbs, inline up to 128 bits; the arithmetic is the
  `crates/base/bigint` crate's, which works like LLVM's APInt), a float, `bool`,
  `char`, string bytes, an aggregate (struct fields, enum variant and payload,
  array elements), or a reference, which holds the value it refers to (a
  slice, its elements), never an address. Integer arithmetic wraps to the type's width, as the fixtures
  expect (`127i8 + 1i8 == -128i8`); division rounds toward zero, `MIN / -1` is
  `MIN`; division by zero and out-of-range shifts give no value (they trap at
  run time). The same functions serve the checker's folding and the interpreter.
- **Operators.** `BinaryOp` and `UnaryOp`, mapped once from tokens by check;
  THIR, MIR, the interpreter and LLVM read them.

## Constant evaluation

One owner for the meaning of each numeric operation: the `eval` crate's
functions, on top of `bigint` for integer arithmetic. Two paths reuse them:

- **Check folds** scalar expressions and names of known constants while building
  ordinary THIR. A known field or index value read takes only the selected part,
  even in runtime code.
- **The interpreter** runs checked expressions that must produce a compile-time
  value (`Checker::evaluate_constant`). Expressions lower to the same MIR as in
  runtime code (`docs/feature-free-mir.md`), entered without runtime arguments.
  An expression entry takes only its reachable temporaries and enclosing
  variables. A use that needs an enclosing variable's bytes fails. A
  variable, field or array element can reach an ignored parameter without
  supplying those bytes. Selecting it still requires the addresses,
  indexes and bounds checks along the way.
  Unused arithmetic can also pass over a whole variable's bytes. The
  interpreter records the selected parts in execution order so flow can
  check their uses at the constant's position.
  A closed result can still have open operands. For example, `x == x`
  returns `bool` even when `x` has type `T`. Lowering needs a known
  layout for each slot, a decided operation for each expression and
  concrete arguments for each generic call, even in skipped branches.
  A slice has a known size, but slicing it needs the element size too.
  The generic check still rejects required runtime reads, including
  arguments to open calls. A known condition selects the required arm
  of `if`, `&&`, `||` or `orelse`. Conditional reads wait for the concrete
  copy when the condition is unknown.
  Calls inside the expression use ordinary argument and result passing. When
  an inferred array needs a spread count, the same evaluator can compute a
  range, a slice or just its bounds. The checked expression keeps the result
  and any moves or borrows from the calculation. It runs the calculation once.
- **Result extraction** reads the target layout into a portable structural
  payload with no padding or process-local addresses: a reference or slice is
  read as what it refers to, so the run's first call never ends what it made
  (no `dead` for its temporaries, which the loan check takes as lasting). It
  bounds expanded depth and size, including repeated zero-size values and what
  is behind references.
- **Constants in the program.** Lowering keeps a constant with parts, or one
  that is lent, as read-only data once per body (`lower::constants`,
  `mir::Global::Data`): its laid out bytes, with the addresses of other
  globals where it refers to them. A use reads the data in place. The data
  lasts for the whole run, so a reference to it holds no loan.
- **At compile time,** the interpreter uses its own addresses for references,
  slices and raw pointers. It checks each memory access.
  Calls to `print` and `extern` functions are errors at compile time (T0044),
  as are a `panic`, a failed check, a bad address, running out of stack,
  100,000 calls at once and more than 1,000,000 steps (owner, 2026-10-26: a
  fixed limit, no setting until a program needs one), where each
  instruction is a step and each 256 bytes copied count as a step too. The error is
  at the compile-time expression, with a label where the run stopped. A constant's value goes into
  the program, and only the running program knows an address, so a constant may
  use an address but not read it (owner, 2026-11-01). `@`, storing a pointer,
  passing it, using it to read or write, and comparing it with `none` all run.
  Comparing two addresses, a cast between raw pointer types and a pointer as
  the final value stop the run. A cast is the only way to a pointer's bytes or
  to what is next to a value, as there is no pointer arithmetic. Rust allows
  such casts and reads the bytes behind them; Peeper's addresses are plain
  numbers, so it stops at the cast.
  Memory is stricter here too, as in Rust, where each thing is its own
  allocation. Each call's frame and each slot (a variable or a temporary),
  each time it starts, is a block of memory never used before (256 MiB in
  all), and a slot's `dead` ends its block. So a pointer to what ended stops
  the run at its next use, and one from an earlier pass of a loop cannot
  reach this pass's variable.
- **A whole program** runs on the same interpreter (`interpreter::program::run`,
  through `compile::interpret`), which is how a web page runs code with no
  clang or LLVM, and what the experimental `peeper run -interpret` does in a
  terminal. Each run fixture that should build and takes no arguments is checked
  through that command, so it must print and exit as the compiled program does. There `print`, panics and the runtime's `alloc`, `free`,
  `calloc`, `write`, `read` (always empty) and `exit` work, and any other
  `extern` stops the run by its name. Output is kept as ordered pieces, each
  with its stream. Limits, each a panic with exit code 101: 2,000,000,000 steps,
  1 MiB of output, 256 MiB of data, 8 MiB of stack, 100,000 calls at once. Past
  10,000 pieces, output joins the last piece, so it stays in order but can be
  marked as the wrong stream. A program with any error, the loader's included,
  does not start. Numbers print through `runtime/number_text.rs`, the runtime's
  own file, which `runtime_abi` includes by `#[path]`, so a run and a compiled program
  print the same text.

Neither driver implements an operation itself, so the two cannot disagree.

## Integer values must match LLVM

The Go compiler shipped three bugs where a folded value and the value LLVM
computed differed (issues #154, #155, PR #158). The rules that prevent them:

1. **One value, one type.** A constant's bits are read only through the type
   check gave it. Nothing evaluates a constant again under another type (#154
   read a checked `i64` index again as the default `i32`: 4294967296 became 0).
2. **A constant is stored with its declared type** after its initializer's
   conversion; a constant that cannot be emitted is an error, never a silently
   missing symbol (#155).
3. **Widening follows the source's signedness.** Where LLVM needs a wider
   operand (a shift count), LLVM emission extends it explicitly: `zext` for
   unsigned, `sext` for signed. An index reaches LLVM a `usize`, converted in
   MIR by lowering, whose `convert` extends it the same way. LLVM sign-extends
   a narrow GEP index by itself, which read `u1` 1 as -1 (#158).
4. **A shift count has its own type** (`value << count`, fb88e30e). The runtime
   guard compares the count with the width at a type wide enough to hold the
   width; the Go guard wrote the width as a constant of the count's type, so a
   `u2` count compared against 8 cut to 0.
5. **Constants are written from the same bits** (`iN u0x...`), and
   `crates/check/tests/llvm_parity.rs` runs every operator on widths 1
   to 1000 in `lli` and in `model` and requires equal bits.

Floats (`f32`, `f64`) follow the same idea:

6. **Each precision computes in itself.** An `f32` operation is done in `f32`,
   never kept in `f64` between operations; `%` is `frem` (C `fmod`). The parity
   test covers both precisions with zeros, infinities, NaN, subnormals and
   random bits.
7. **A float constant is its bits.** `Value::Float` holds the `f64` bits (an
   `f32` widened exactly) and LLVM gets them as a double hex constant
   (`float 0x3FB99999A0000000`), never as decimal text.
8. **`==` is `fcmp oeq`, `!=` is `fcmp une`,** the others ordered (`olt` ...):
   NaN equals nothing and differs from everything, as in Rust and the Go
   backend.
9. **Which NaN is not specified.** A folded NaN may have other sign or payload
   bits than the NaN the machine makes at run time; LLVM's own folding differs
   from its generated code the same way (73 of 7,200 cases in the parity test).
10. **A float literal is parsed straight to its precision.** Parsing an `f32`
    literal as `f64` and then rounding to `f32` rounds twice and can give the
    wrong `f32` (the Go compiler did this).
11. **Programs using float `%` link the C math library** (`-lm`): LLVM turns
    `frem` into a call to `fmod` or `fmodf`.

## Scheduling per declaration

```
declared_type(d)  the type of a type declaration, alias, function or method
constant(d)       the type and value of module constant d (without a written
                  type, its type is its value's)
body(d)           THIR of function d (needs the function types it calls)
mir(d)            MIR of function d (needs body(d)); also asked for by a call run at compile time
```

- Each module has one stable result slot per declaration (`DefId`).
  `Checker::check_once` fills an empty slot on the first request.
  A failed constant occupies its slot. When a function's `where` fails,
  only its own body can use the recovered signature. Calls remain invalid
  and the body cannot be lowered. A module function's signature and body
  can be reused independently.
- The checker resolves local names in the body that declares them.
  [`Checker::declare_types`](../crates/check/src/core/results.rs) checks a
  module's types and aliases before the ordinary declaration walk.
  A struct can point to itself because `*T` needs only the identity of
  `T`. Holding `T` by value requires its definition and would form a cycle.
  [`Types`](../crates/model/src/semantic_types.rs) keeps the same ID when
  a struct definition replaces its name. On an edit, `begin_reuse` keeps
  interned names and sets aside definitions until the checker accepts them.
- The stack holds active checks. Each frame identifies the source being
  read and the result that owns its diagnostics and dependencies. For
  example, reading a callee's signature at a call belongs to the caller.
  The original declaration owns its editor facts. The active frame
  distinguishes it from a signature read or a specialization regardless
  of which copies have been cached.
  Asking for an unfinished declaration again (`const A = B; const B = A;`)
  reports one cycle (T0013) under the first frame in that cycle, with a
  label at each use.
- The project loader collects declarations and module names.
  `compile::run` creates `check::Tables` and borrows them through a
  `check::Checker` for each request. The driver walks the modules,
  reuses unchanged results and lowers checked bodies.
  Programs with a missing module or an import cycle are not checked. One
  with a syntax hole is checked, for an editor's facts, but what the check
  finds is reported only once the hole is filled (`compile::reported`).
- The model is a hybrid. Across modules: the program's order, so imported
  declarations are always ready (import cycles are already errors), and
  independent modules can run on separate threads (not yet: `compile` walks
  them one by one). Inside a module: on demand, in the
  order declarations ask for each other. This replaces the per-module phase
  contract of `architecture.md`.
- Every declaration is checked, used or not, so errors in unused code are still
  reported (unlike Zig).
- The checker stops a whole expansion at its first limit to bound branching
  recursion. If an independent caller requests the very branch that hit
  the recursive limit, that branch keeps the cutoff and the original
  caller can finish its other checks. Generics owns this decision.
- The session (`compile::session`) builds a function's body on first use,
  either during the compile's walk or for a call run at compile time.
  A check asks the session for a run through `check::Services`.
  The checker no longer calls
  `lower` or `flow` (2026-12-06, which replaces the owner's 2026-10-26
  choice that check call them).
- During constant evaluation the interpreter requests a function's MIR
  on its first call. Flow needs early results only from calls that
  can store a reference through an argument, return a
  reference from an argument, or supply a method table entry. Lowering
  records whether an argument permits storing a reference. For example,
  `&mut i32` and `&mut &i32` have the same machine representation, but
  only the latter can receive a reference. An array element, record
  field or variant payload follows the same rule.
  Executing a call to a function still being checked is a cycle (T0013).
  A call on a skipped branch can still matter for the function's borrow
  effects. A module constant and its readers finish computing their values
  before the session prepares those calls.
- When a constant needs the borrow effects of a function still being checked,
  flow keeps the executed blocks and where execution stopped in the last
  block. A later failure, even inside a callee, cannot hide an earlier
  conflict. Once the selected callees are ready, the loan checker checks
  only the executed path.
- Only tracked readers can use a value awaiting a borrow check. A reader
  can depend on a declaration, an executed call or the borrow effects of
  a skipped call. Top-level requests wait for validation.
- If a value fails, the checker withdraws dependent results, diagnostics,
  facts and generic requests before retrying any reader. Only failures
  independent of other rejected groups can be replayed. The session
  discards affected MIR and asks flow to recalculate borrow effects for
  surviving callers. Original dependencies still count for future edits.
- If a separate error blocks execution, a waiting constant can still need
  evidence of a store or the origin of a return. Lowering keeps complete
  operations for the loan check alone. An invalid operand cannot select a
  call. No partial body goes to the interpreter or output.

## Function output

When output is requested, [`Session::hand_on`](../crates/driver/compile/src/session.rs)
delivers each newly checked concrete body once for the module that built
it. A body built early for a constant waits for its turn. When a caller
awaits a reuse decision or any borrow checks are outstanding, the session
queues function IDs in order. A failed body check can yield a callback with
`mir: None`. A missing body or unusable signature yields no callback.

- Plain `peeper check` and background editor checks request no output.
- The [CLI](../crates/driver/peeper/src/driver.rs) requests `Output::WithThir`
  only for a THIR dump. With `Output::Mir`, even early and delayed bodies
  can release their trees. [THIR and MIR dumps](../crates/driver/peeper/src/dump.rs)
  list each body with MIR once under its declaration's module.
- [`compile::interpret`](../crates/driver/compile/src/lib.rs) collects MIR
  by `DeclarationCopy` for the whole program. [LLVM](#llvm) needs a
  definition of a shared generic copy in each module that uses it.

Reusing a body restores its MIR and loan summary without replaying the
callback. Reusing the whole program skips all callbacks. Builds, dumps and
whole-program interpretation start fresh to get complete output.

## Reuse between compiles and the language server

[`compile::run`](../crates/driver/compile/src/lib.rs) takes two independent
choices through `Results`. `Results::default()` starts fresh.
`Results::reusable()` records dependencies and keeps snapshots, build
results and loan summaries for the next compile. Either can use
`observe::<Index>()` to collect name facts. Enabling it on results without
facts forces a fresh check. The [language server](../crates/driver/lsp/src/checked.rs)
requests both.

The [driver](../crates/driver/compile/src/incremental.rs) can return unchanged
results immediately when the target, module slots, active files and
import resolution still match and the same source objects are in use.
After an edit it can [reuse results per declaration and concrete copy](reuse-per-declaration.md#9-what-was-built).
The driver [validates declarations and the exact function bodies](../crates/driver/compile/src/incremental/reuse.rs) reached
by compile-time evaluation. A constant can reuse a run only if those bodies
were themselves reused. For runtime calls, an unchanged caller can wait
until the driver can compare the callee's loan summary. The driver restores
a function copy's signature and body together. It starts new checks in
the normal module walk, so the current program determines where a cycle
starts. Only a current use can request a new copy.

<details>
<summary>Previous module cache and its measurements</summary>

Owner's choice (2026-10-17): reuse per module, as Go's and Zig's caches do, not
per declaration. `compile::run` takes the previous compile's `Results` and
gives new ones; the command line passes `Results::default()`, so a cold
compile pays nothing extra. A module is not checked again when its text is
unchanged and each thing its check read of another module (the prelude
included) is unchanged: it keeps its diagnostics. The checker records what it
reads where it reads it (`check/src/base/summary.rs`): a declaration it asks
for or brings in through a type, a name it looks up, found or not, and a list
of names "did you mean" reads. Each is kept by a key that outlives a compile
(`SummaryKey`: a declaration by its path, `Point::Sum`) with the fingerprint
its module's summary gave it. A declaration's fingerprint hashes its place,
its entry, its checked type, value or members, and a function's loan
summary; another declaration it names is hashed by module and name, so a
change in it reaches only the modules that read it. A name's fingerprint is
that of the declaration it stands for. Adding a function after the others
checks only modules that looked up its name; adding one before them moves
the rest, and checks the modules that read those. A function's summary does
not normally include its body. The table that checks a const expression
also records the modules of bodies prepared for checking and evaluation
(`ModuleChecks::const_body_dependencies`). It is reused only if those
modules were too. A generic copy records those dependencies in the caller's
table, independently of where its diagnostics point.

What checking a module found is one value, kept between compiles
(`check::ModuleChecks`): its source, summary, reads, diagnostics, loan
summaries, and its type table with what its check found there. The checker
decides reuse (`Checker::reuse`) and takes the kept value whole; the driver
only orders the modules. A reused module keeps its table, so nothing of it
is checked again, while it and every module before it keep their places in
the program's order: the table names modules and declarations by their
places, and a declaration that moved has changed the fingerprint of every
read of it. Without its table, its declarations are checked again as others
ask for them, and what that finds is not reported again. THIR and MIR are
rebuilt. Spans stay
absolute: a module is redone whole. A diagnostic
may point into another module's file (where a type is declared, the function
a constant ran), so a module is also reused only if each module its
diagnostics point into is.

Measured on a generated 20k-function program (100-function modules): a full
check costs about 160 ms; after a body edit the next compile takes about 9 ms,
and after a constant's value changes about 10 ms (two modules). Collecting
every module's names again is most of what remains (about 7 ms).

</details>

The [LSP server](../crates/driver/lsp/src/lib.rs) runs in both
`peeper lsp` and the [browser](../crates/driver/browser/src/lib.rs).
It keeps open files' text, which `project::load` reads before the disk.
Each project keeps its latest loaded program for editor queries,
including a load with import errors. Its last compile's `Results` are kept
separately for the next successful load to reuse. A change is checked 200 ms
after the last keystroke; opening, saving and closing a file are checked at
once. Saving verifies closed dependencies on disk even when their stamps match.

The checker resolves names written in source. [Completion](../crates/driver/editor/src/completion/names.rs)
lists candidates using the same scope and visibility rules. A fact records
what the checker learned at a span of source text. For example, if
`main` calls `lib::Id(42)`, the use of `Id` belongs to `main` even though the
declaration belongs to `lib`. Checking another copy of `Id` adds no second
set of facts for its source.

Each project assigns its own module IDs. The server uses `Program::module_id`
to find the requested file among active modules in each load. A disconnected
file keeps its slot. The next compile drops its results and editor facts.

- **Semantic tokens and highlights** read the requested module's facts from
  `compile::Results`. A declaration's own name comes from the module's
  declaration index. **References and rename** start with the same local
  lookup, then look for uses across the program. The server withholds
  answers based on saved facts while a project edit is pending or the
  latest load cannot be checked.
- **Hover, go to definition and completion** use [`editor::checks_at`](../crates/driver/editor/src/lib.rs)
  to check the declaration at the cursor with fresh tables. Details such as
  a generic call's specialized signature stay local to the query. During a
  pending edit the server reloads the program with the open files' current
  text so these queries can answer before the next background check.

## THIR

One per function body, in arenas like the AST. Every expression has a `TypeId`
and a span; every name is resolved to a local or a `DefId`; an expression whose
value is known at compile time is a constant node holding its value, and keeps
its span for messages. Implicit steps the source leaves out (an implicit
conversion, an auto reference) are explicit nodes.

A written `return` and a function tail both produce a THIR `Return`.
The checker follows its operand through block results, choices, conversions,
temporaries and the pointer in an offset. If a local address supplies that
value, T0036 marks the address and its declaration. This also works for a
generic body before any copy has MIR. The check stops at variables, calls
and reads from storage. Following stored pointers such as `let p = @x; p`
needs flow analysis alongside [#93](https://github.com/PeeperLanguage/peeper/issues/93).

## MIR

One graph per function, of core concepts only (the `mir` crate; every
instruction is in docs/feature-free-mir.md, section 3): registers of a
machine class (`i8` to `i128`, `f32`, `f64`, `ptr`) and slots of bytes. No
part of it names a language feature: a struct is a slot with offsets, a
slice two words, an interface value two pointers, a method call a load from
a table and a call through the pointer. It is shaped like LLVM IR at `-O0`
(what clang emits before optimizing), so writing LLVM text is a direct walk,
and every part keeps the source place it came from. Decided by the owner:
flat and close to LLVM (2026-10-17), core concepts only (2026-11-10). The
logic lives in the `lower` crate, the only phase after checking that reads
the checker's types.

- **Slots.** Each parameter, `let` and temporary is a slot of a size and an
  alignment, with the offset of each pointer in it that may hold a loan
  (`Slot::holders`): an `alloca` in LLVM, and a `dbg.declare` for a named
  one, so a debugger finds it by name. Values reach a slot only through
  `store` or a `copy` of bytes, and leave it only through `load`.
- **Places.** A place starts at a slot or a pointer value. Steps select a
  field (`.1 +8`), a byte offset (`+8`), the value behind a pointer (`*`),
  one element (`%3 * 4 of 6`) or a suffix (`%3.. * 4 of 6`).
- **Instructions.** A block is a list of instructions, each one operation
  whose id is the value it gives (`%3 = add i32 %1, %2`): `load`, `store`,
  `copy`, integer and float operations and comparisons, `convert`, `call`
  (with how each argument is passed: in a register, or in memory by its
  address; for a C function, how C passes it too), `check` with the message
  a failure prints, `borrow` and `address` of a place, and events for the
  path checks. A result kept in memory is
  written to the place `result`, and a call names the place it writes
  such a result into (`call make() into 16 p.0`). Operands are a constant, an
  argument, a global or an earlier instruction's value, never a slot. Every
  instruction keeps the span of the expression it came from: LLVM's `!dbg`
  line, and where an error points.
- **Method calls.** A call through an interface table passes the receiver
  by address. A Peeper method taking `self` uses the caller's private copy,
  including for scalar receivers. A direct call uses the same convention.
  Borrowed receivers keep their reference representation. Ordinary value
  arguments, results and C calls keep their existing conventions.
- **Terminators.** Each block ends in one: `jump`, `branch` (with the span
  of its condition), `return` for a written `return`, `panic` for a written
  `panic "message"` (no successor and no `dead`: a panic does not
  unwind), or `fall off` at the closing `}` of every function (LLVM gets
  `ret void` without a result; with one, the missing-return check reports
  it when it is reachable, and LLVM gets `unreachable`). `&&` and `||` store
  each side's value into a hidden `i8` slot: there is no `phi` (owner,
  2026-11-10).
- **Single assignment by construction.** An instruction's value is written once
  and used after it, so the path checks only follow slots.

```
fn f(a: i32) -> i32 { let b = a * 2; if b > 3 { return b; } return 0; }

  bb0:
    store i32 a.0, arg0
    %1 = load i32 a.0
    %2 = mul i32 %1, 2
    store i32 b.1, %2
    %4 = load i32 b.1
    %5 = slt i32 3, %4
    branch %5, bb1, bb2
  bb1:
    %6 = load i32 b.1
    dead b.1
    dead a.0
    return %6
  bb2:
    dead b.1
    dead a.0
    return 0
  bb3:
    jump bb2
  bb4:
    dead b.1
    dead a.0
    fall off at `}`
```

Path checks share one fixed-point algorithm over the blocks. Only the
loan check can use a partial body as described above. The LLVM
writer and the interpreter both read MIR; nothing below MIR reads THIR or a
type. Nothing removes what the path checks needed: a block no path reaches
(`bb3`, `bb4` above) stays in the MIR, the LLVM writer leaves it out and jumps
past empty blocks. The writer, missing-return check and unreachable-code
check use [`Body::native_instructions`](../crates/mir/src/lib.rs) to select
the instructions that produce native code. The filter and the writer share
`mir::no_native_code!`. A new instruction needs a native implementation or
an explicit skip. Loan checks and the interpreter still see the full body.
For example, the interpreter uses `locate` and `read` to track constant captures.

The missing-return check (T0017, `flow`) reports a function whose
`fall off` block is reachable. It walks back from that block through blocks
with no code that runs; on each path, the first branch met names its condition
("if this is false, nothing is returned"), and the first block with
code names its last instruction ("this path ends without returning"). When the
end block itself has code, only the end is named, since one `return`
there fixes every path. A body with checking errors skips this check.

The variable state check (`flow::variable_state::report_variable_state_errors`)
tracks three facts per slot at block entry. Has every incoming path initialized
it? Has any path initialized it? Has any path moved the whole value without
replacing it? A whole write sets both initialization bits and clears all moves.
`Dead` restores the declaration's initial state for the next loop iteration.

For a move of an owned part, flow keeps the instruction ID. Its place already
identifies each field and known array index, even when the element has no bytes.
At a join, keep moves still outstanding on either path. After taking
`a[0].left`, code may read `a[0].right`. Using all of `a` requires replacing
`a[0].left`, `a[0]` or `a` on every path where it was taken. Writing
`a[i].left` cannot prove a repair. Writing inside a missing parent requires
restoring that parent first.

Lowering decides what copies (`Type::is_copy`: numbers, `bool`, `&cstr`,
`&T`): a read of a place whose type does not copy is followed by a `moved`
of that place. So the check never looks at types to tell a copy from a
move.

The checker resolves a standalone variable name such as `item;` for
diagnostics and editor references. It produces no instruction, takes
no ownership and keeps no loan alive. A binding such as `let y = item;`
still takes the value.

For `x + y;`, flow checks both operands through `read` instructions. The
unused sum needs no loads of x and y and no addition. In `x + f();` the
call still runs. Operations that can fail, such as integer division and
indexing, keep their checks. A discarded memory access such as `a[i];`
still checks the addressed range in the interpreter.

For `let .{ x, ... } = rows[i()]`, THIR prepares the place once. The same
place supplies every test and binding in a `match`. Lowering emits the index
and bounds check once and records the place in `Locate`. Flow checks its
availability even when the pattern ignores every part. Only the parts a
pattern tests or binds are read, so a borrow of `rows[0].y` can stay live.
An ignored pattern still requires an available root and readable pointers.
In `const K = match a[0] { _ => 7 };` the interpreter checks the index
without reading the element. It returns `Locate` for the captured array
so flow can still reject an unset or moved `a` after the match folds to 7.
Ordinary bindings use the same places as direct access. When a binding takes
part of a tagged payload, THIR groups the reads before moving the outermost
tagged value once. Siblings outside that value stay usable.

A place (`mir::Place`) is a root and the steps from it, as in Rust's MIR:
`r.*.y` can be `r.0[*, .1 +4]`, through the reference in `r`, then its
second field 4 bytes in. The
checker makes the implicit step of `r.x` an explicit `Dereference` in THIR,
and lowering turns each into a `*` step and each field into its number and offset, so
neither the checks nor the LLVM writer works it out from types. A reference
or raw pointer may be in a field, and `pp.*.*` takes two steps, so a `*` may
be any step. Each element's index is
computed before the place is used, in the order written, and each dereference
reads its pointer only then, as rustc does: in `p.*[f(@p)]` a call that
repoints `p` changes which array is read (owner, 2026-10-29). Lowering checks
each index right after computing it, as rustc does, and the step keeps it as
a `usize`: against an array's length, unless it is a constant the checker
found inside, or a slice's, loaded then from the slice's second word. So
in `s[g()][h()]` a `g` outside stops the program before `h` runs (owner,
2026-11-03), and the backends and the interpreter only turn a place into an
address. That load reads only the slice's own storage, as rustc's shallow
read: a loan of its elements does not stop it, `.len` keeps no loan (owner,
2026-11-11), and the use that follows is checked in full. Nothing may change the slice between its check and that use
(rustc's E0510). No expression holds an assignment and no slice is reached
through a raw pointer, but a call in a later index, or in a range's end, may
store a new slice through a `&mut` of the checked one. So when a later part
has a call, lowering lends the checked slice, shared, at its check, and a
`hold` of that loan after the last part keeps it in use: the call's `&mut s`
in `s[2][Repoint(&mut s, &short[..])]` is then a loan error (owner,
2026-11-23). A `hold` runs no code; an index with no later call gets none.

Assignment evaluates its right-hand side before taking the destination.
Arithmetic compound assignment (`+=`, `-=`, `*=`, `/=`, `%=`) then reads the
old value and writes the result using the same place. Destination expressions
and bounds checks run once; the read must see an already initialized value.

`&place` and
`&mut place` are a `borrow` of the place, its address. The checker also makes
the spec's reborrow explicit: a `&mut` in a variable passed to a call becomes a
`Borrow` of what it refers to, so the variable stays usable; a `let` moves it.
`@place` is an `address` of the place: the same address as a `borrow`, and
the place must be set, but it makes no loan, so nothing checks how the raw
pointer is used. A `.*` of a typed raw pointer is the same `Dereference` step
as a reference's.

A call of a function with a `...` parameter has no IR of its own. The checker
writes what `f(1, a...)` stands for, the `Borrow` of a `Temporary` holding an
`ArrayLiteral` of the last arguments, or passes a slice spread alone as it is,
so moves, drops and loans need no rule for it.

A value in no variable that is lent, indexed or gone through (`&make()`,
`make()[0]`, `id(&mut x).*`) is THIR's `Temporary`: a hidden variable the
value is stored into where it is computed, so it runs in the order written,
and the place starts there. As in Rust, a temporary ends with its statement;
one in an `if` or loop condition ends before the branch, in each pass, and
one in a side of `&&` or `||` with that side. The value a `let` gives its
variable, or an assignment gives a place in a variable's own storage (the
variable, or a field or element of it, not behind a reference:
`ThirBuilder::place_root` finds no pointer), keeps every temporary made in
computing it as long as that variable (`let r = &make();`, `r = &make();`,
`p.first = &make()[0];`, `let r = id(&num());`, `let p = Pair::{ first =
&5, second = &6 };`), so whatever loan the variable may hold lasts as long as it does; the
loan check follows uses, so keeping one nothing holds refuses nothing. The
checker marks each with the variable as `kept_by` (`Body::keep_temporaries`,
over every part of the value); lowering finds them before any code and puts
each in scope just before its variable (`Lowering::declare`), so it ends with
it on every path. One kept in a loop is the same storage in each pass, so the
loan check refuses a change to it while an older holder still uses it. A
`for` loop keeps every temporary of its iterable to the loop's end: its
hidden `let` of the array keeps them with the array's variable, which ends
with the block around the loop. Its own
storage is never written (T0007, "cannot assign to a temporary value") and its
address never taken (T0004, "cannot take address of a temporary value", Rust's
E0745), since it is gone before anything could read it; through a reference
it holds, both are normal: `id(&mut x).* = 7`. `&mut` of a constant's name is
an error (T0018, "cannot mutably borrow constant `LIMIT`"), since a write
would change every use. `&LIMIT`, `&TABLE[i]` and `&TABLE` lend the constant's
own data, which lasts for the whole run, so a function may return them.
`&mut TABLE[i]` lends a copy made for it, and `&5`, `&mut 5` and
`&mut (LIMIT + 1)` are temporaries: such a reference cannot outlive its
statement unless a `let` or an assignment keeps it.

A slice (`&[]T`, `&mut []T`) is its own type. Each value carries the address
of its elements and their count. Slices and references follow the same loan
rules. The write checks use `Type::borrows` for both. A slice may be an
array element, a struct field or behind a reference, never behind a raw
pointer. THIR writes
`s[i]` as an `Index` of `s` with no dereference; lowering adds a `*` step
through the slice's first word before the index, so a write through a slice
is behind a reference for every check, as `r.*[i]` is. `&a` where a slice is expected is
a `Borrow` of `a` with the slice type (`Conversion::Reborrow`); a borrow of a
slice place as a slice (a `&mut []` lent again, or used as a `&[]`) is a
`Borrow` of its elements, `s.*`; as `&&[]T` it is a `Borrow` of the slice
itself (`Types::lends_slice_elements`, which the write check and lowering
both ask). `s.len` loads the slice's second word, never moving a
`&mut []`: a read of the slice that keeps no loan.

An owned interface (`Shape`, `Type::Interface`) is laid out as an interface
reference: the address of the struct it took and that struct's table. A
struct where a `Shape` is expected (`Conversion::ToInterface`) is moved into
a hidden variable, a `Temporary` that a `let` or an assignment keeps as long
as the variable it sets, and THIR's `ToInterface` of a `&mut` `Borrow` of it views it; so the
`Shape` holds a `&mut` loan on that variable (`Types::holds_loans`), and
the loan check keeps it inside the struct's block and refuses to return it
(T0036). A borrow of a `Shape`
place, `&s` or a method's `&self`, is a `Borrow` of `s.*`, which lends
again what it views as its own two words (`Place::lent_again`); a method
taking `self` whole moves `s` and gets the struct's address. A struct
field, an array or slice element holds a `Shape` as it holds any loan
holder (`Types::holders_in`, `layout`): `h.shape = Circle::{ radius = 1 };`
and `all[1] = Circle::{ radius = 1 };` keep the new struct as long as `h`
and `all`. A `Shape` is not yet a type argument or reached through a raw
pointer.

For `x: &mut Shape`, the address points at the concrete value. A mutable
method or a reborrow such as `&mut x.*` can use that value. The checker
rejects `x.* = next` because replacing the interface needs storage for
both the address and the method table. An owned variable, field or element
has that storage. For example, `h.shape = next` works through `h: &mut Holder`
when the field has type `Shape`.

`&a[i..j]` (or `&mut`, or `..=`) is THIR's `Slice` of the array place `a`,
each end left out or an integer of any type, as an index is; ends known at
compile time are checked there. Lowering makes it a `borrow` of the
element at `i`, stored as the slice's first word, with the count `n = j - i`
stored after it as a `usize`. The loan check sees one borrow of `a` from
element `i` to the array's end, two-phase `&mut` included, so the elements
before `i` stay free (owner, 2026-11-11). Each end not
known at compile time is checked before that by `Check`s that lowering
writes: an end no wider than a `usize` is converted first (a negative one,
extended, is above any length), a wider one is compared in its own type
before it is cut down; a `..=` end is checked below the length before one is
added, and the ends against each other unless a start of 0 or an end at the
length makes them in order.

`&s[i..j]` of a slice `s` is the same `Slice`, of the slice place, and the
same `borrow`, of the element at `i` behind it (`s.0[*, %i * 4]`). The
length is the slice's, loaded once before, so every end but a
start of 0 is checked when the program runs, even a constant one; the
checker rejects only constant ends that no slice can hold (negative, past
the target's `usize`) or that are out of order. `&mut` needs a `&mut []`
source, as writing through a slice does.

`for v in s` over a slice is THIR's array loop: the slice is held in a
hidden variable (a `&mut []` lent again, so `s` is usable after), the range
ends at its `len`, read once before the first pass, and each pass sets `v`
to `&items[i]` or `&mut items[i]`, as for a loop over a reference. The loop
lends the slice for all its passes, so its body cannot use `s`.

An ordinary array entry contributes one element. A spread contributes the
length of its collection. A fixed array supplies that length through its type.
For a slice, a constant value or known bounds can supply it. For example,
`[0, &s[1..3]...]` has three elements even when `s` is a runtime parameter.
The slice still checks that it can read those elements at runtime. An omitted
upper bound needs the source length. If the count is unknown, a written
destination such as `let a: [2]i32 = [s...];` checks it at runtime.

Packing a slice copies its elements, so they must support copying. A
`&mut []` variable is lent as a `&[]` and stays usable. A lone variadic
slice spread can lend the slice directly without constructing an array.

A use that may touch a missing value is T0034. The error labels the
unrepaired moves that affect that use. An uninitialized variable gives
T0039. A write through a reference only reads its variable. Moving through
a reference, pointer or runtime index is T0035. A `store` to
a variable without `mut` that may already be set is T0007 ("cannot assign
twice to immutable `x`"). So `let x: T;` may be set once later even without
`mut`: check rejects other assignments to a variable without `mut` only when
its `let` has a value. Only a `let` without a value starts unset and only a
variable whose type moves can be moved, so the check is skipped for a function
where every variable starts set and copies (decided by the owner, 2026-10-17;
extended to moves 2026-10-23).

The loan check (T0037, `flow::loans::Analysis`) rejects an access that a
reference still in use forbids. A loan is one `borrow`; it lasts until the
last use of a reference holding it (owner, 2026-10-23), found by liveness of
its holders: each reference or slice in a variable or value, a struct's fields
and an array's elements one by one, however deep (owner, 2026-11-01; arrays,
one set per element, 2026-11-08). A struct or an array holds at most 4,096 of
them (P0011): each is kept apart, and a struct holding the last one twice
doubles them. So
each field keeps its own loans, as if it had a lifetime of its own in Rust, with
no syntax: `p.second` read out of `p`
holds only the loans of `second`. Liveness is per holder too (owner,
2026-11-08: accept what Peeper proves safe, though Rust refuses it): reading
`p.second` uses only its holders, so `a = 3; print(p.second.*);` is accepted
when only `first` borrows `a`, and a whole use of `p` uses them all. Each
holder a call returns holds every loan of the arguments its origins name, as
callers read only the signature. A `borrow` of a place holds the loans of the
holders in or on the way to it: `&mut r.*` holds `r`'s, so what `r` refers to
stays borrowed while the new reference is in use, and `&p` holds `p`'s, so what
is read through the reference still counts them. A place names its holders
exactly when every step has a fixed byte offset: a write there, as
to a whole variable, replaces their loans (owner, 2026-11-08), and ends each
loan of a place through it, which now names what the new reference points
to. An index known only when the program runs may be any element: a read
uses that part of every element's holders and a store adds to each; a
spread of a length known while compiling writes each element exactly
(owner, 2026-11-11). A loan stored behind a reference to a variable of the
function, or a field or element of one, is added to the holders of each
place the reference may point to, as its own borrows say (owner,
2026-11-23). Lowering marks each `store` and `copy` whose value may hold a
loan (`holds_loans`), since a raw pointer has the class of a reference and
holds none. A store behind a parameter's reference goes in the function's
loan summary (`flow::loans::LoanSummary`), found from its body with no
annotation (owner, 2026-11-23): each call adds the stored loans to what the
argument points to, so `p.input = &p.input[1..]` through `p: &mut Parser`
is accepted, and a caller's check changes when the body does. It may not
store a reference to the function's own storage (T0036) or to what that
parameter points to, which would then hold itself (T0007). A store two
pointers deep is refused (T0043, "storing a reference here is not
supported"): it would outlive what it borrows unseen. A function whose
summary stores may not be called through its address, as a function value
or an interface's method (T0043), since that call has no summary. The
session passes MIR and body availability to `loans::Analysis::check_function`.
Before a constant runs, `Analysis::settle` checks the complete groups it
reaches (`Scope::Reached`). Before comparing waiting callers, the driver
asks flow to finish all complete groups (`Scope::Ready`). Both leave groups
that depend on unfinished bodies pending. At module end (`Scope::ModuleEnd`)
flow finishes the remaining checks. In each case callees come first and
recursive groups repeat until summaries stop changing.
The driver compares each concrete callee's summary when deciding
whether to reuse a caller after an edit. Nothing
goes through a raw pointer to a value that holds a reference nor takes its
address (T0043), since no pointer says what it may point into; a written
`*T` only names `T`, unless `T` is itself a reference, slice or interface
reference. An `extern` function takes no reference to such a value, since C
could keep what it holds. A `&mut`
field is lent again where a `&mut` variable is, as a call argument or loop
iterable, and never moved out (T0035): `&mut h.value.*`, or `h.value` there.
A shared loan forbids
changing, moving, ending and `&mut` borrowing its place; a `&mut` loan
forbids every access. The loan check compares fields and element ranges
at each level both places reach. A borrowed field stays protected even
when it takes zero bytes and shares an address with its sibling.
A runtime index can select the same part of any element. A slice reaches
from its start to the array's end. A slice starting at the end protects
no elements but still needs live storage. Lowering writes a `dead` at a block's `}`, and at a
`break`, `continue` or `return` that leaves the block, for each variable of
that block, and one where each temporary ends; it writes no code
(`InstructionKind::runs`) and is how a reference that outlives its variable
is caught. Changing a variable, or its
scope ending, does not touch a loan reached through the reference stored
in it: `r = &mut b` while `s = &mut r.*` is in use is valid (owner,
2026-10-24). After it, `r.*` names `b`, so the loan of `r.*` ends there and
`s` keeps `a` borrowed through the loans it took from `r`: `r.* = 4` then
`s.* = 3` is valid, as rustc's kill of loans through an overwritten reference
(owner, 2026-10-29). The message names the variable: "`x` is changed while a
`&mut` reference to it is still in use" (events: read, changed, moved,
borrowed, borrowed as `&mut`, gone), a temporary as "a temporary value",
since its code may take several lines, with the help that it lasts until
its statement ends or as long as the variable a `let` or `=` gives it to;
with "reference made here" and
"reference used later here" (owner, 2026-10-24). A function with no
`borrow` is not walked. A `&mut` borrow whose only use is a call argument is
reserved until that call (two-phase, as the spec on `legacy` asks): until
then it acts as a shared loan, so `update(&mut x, read(&x))` and
`take(&mut x, x > 0)` are valid; when the call starts it is checked as a
`&mut` borrow against every reference still in use there, the call's other
arguments included, so `both(&mut x, &x)` is an error, with the note "a
`&mut` argument takes hold when the call starts". An argument passed in
memory is a copy, so a borrow stored there and used only by the call is
reserved too (owner, 2026-11-11).

A function may return a reference (owner, 2026-10-25). Its type's
`origins` are the parameters the result may point into: those `-> &T in a`
or `in (a, b)` names, else every parameter holding a reference, or every one
holding a `&mut` for a `&mut` result. With none, a shared result can only
point into a constant's data, as the check of the body's `return`s makes sure;
a `&mut` result, or one of an `extern` function, whose body no check sees,
needs one. The signature errors are T0016 (and T0002 for a name
that is no parameter). The loan check gives each parameter holding one a
parameter loan, numbered after the borrows, at the entry `store` of its
argument, or at the start for one kept in memory; it conflicts with nothing in the body. A `return` uses its value,
and a returned reference may hold no loan of the function's own storage
(T0036, "returns a reference into `x`, which is gone once the function
returns") and only the parameter loans the origins name (T0016, with the
help "add `b` to `in`"); that check runs before a block's walk, so the
local is not reported again as gone. At a call, the result holds the loans
of the arguments at the callee's origins, so they stay borrowed while it
is in use, and a `&mut` argument there is not reserved: its loan outlives
the call. Callers read only the signature, never the callee's body.

The unreachable-code check (W0001, `flow::unreachable::warn_unreachable_code`)
warns once at the first code of each stretch of blocks no path reaches, such
as code after a `return` ("this never runs"); the blocks that stretch leads to
are not warned about again. Reachability ignores constant values, as for the
missing-return check, and there is no warning that a condition is always true
or false: `if DEBUG` with a constant is how code is switched off (decided by
the owner, 2026-10-17).

The checker warns (W0018) at a `let` that hides an outer `mut` local: the
`let` was likely meant as an assignment, and the outer local is unchanged.
Shadowing an outer scope's name is otherwise silent (decided by the owner). A
block declares each name once: a `let` or body `const` reusing a name of its
own block is T0003, and the first keeps the name; so is a parameter reusing
another's name in the parameter list. The parameters are a scope of their
own, around the body's, so a `let` in the body may hide one (owner,
2026-11-27; until then they were in the body's outermost block). These live in
the checker, which knows the blocks. The blocks are the body's
scopes: THIR's `blocks` arena holds each with its parent, the function's
first, and each local names its block. Lowering copies them into MIR's
`debug_scopes` by the same ids, and stamps each instruction, terminator and
slot with its debug scope; only debug info reads them. The LLVM backend
makes a `DILexicalBlock` of each that declares a variable, under its nearest
such ancestor.

`peeper -dump [thir | mir | ll] <path>` writes the THIR, MIR and LLVM IR of every function
of a program without errors, or only the kind named, one file per module under
build/debug/dumps in the project folder or beside the file
(`myapp:deep/x` to `myapp/deep/x.mir`), like the old `-keep-gen` and rustc's
`-Zdump-mir`. The MIR shown is what the path checks and the backends read,
with the globals each body names after its blocks. The printers are `thir::Body::text` and `mir::Body::text`, beside
the data, and `llvm::Module::text` for `ll`. MIR tests are test programs
with `//@ dump: mir` and a `.mir` file beside them; `PEEPER_BLESS=1`
rewrites the expected files.

## LLVM

[`peeper::write_program`](../crates/driver/peeper/src/lib.rs) passes each
body with MIR to [`FunctionQueue::add`](../crates/backend/llvm/src/write.rs).
While collecting symbols from direct calls and method tables, the queue
uses `CheckedFunction::imported_mir` to look up generic copies built by
other modules. It follows their calls in turn and defines each available
copy once per LLVM module. A worker writes that module's LLVM text using
the classes, sizes, calling conventions and optional debug types from lowering.

- Each slot is an `alloca [size x i8]` with its alignment in an `entry`
  block, then a branch to `bb0`; a slot a debugger shows has
  `llvm.dbg.declare` with its debug type. Each line gets a `!dbg` from its
  span, each function a `DISubprogram`, and each debug scope that declares
  such a slot a `DILexicalBlock`. Debug types are written from a work list,
  so a deep struct or pointer chain does not recurse.
- Symbols: a function's `#[extern("name")]`, else `module_path.name`, a
  copy's `const` arguments after it in `<..>`, quoted. Each is made on the
  compile thread (it needs `Types`) and handed to the worker that writes the
  module.
- An `extern` function is C's, so it has no body, and every other function
  has one; `extern` on a function is the one attribute there is, and any
  other is an error (owner, 2026-10-29). Lowering decides how each of its
  values passes (`lower/core/c_abi.rs`, by `Machine::c_abi`, for 32-bit and
  64-bit targets alike) and puts it in the call's `CSignature`: in a register
  with `signext`/`zeroext`, in `i64` pieces, as a vector (a result only), or
  in memory (`byval`, `sret`, or by address); the writer only follows it. Its
  integers pass as clang passes C's `_BitInt(N)` on the target, with x86-64
  System V's register count; `i128` passes as `__int128` (on Windows x64
  too, owner, 2026-10-29). An integer wider than C has on the target (128
  bits on AArch64) is an error.
- A MIR `Check` branches on its comparison's `i1` to a panic block and
  continues in a new block (`bb3.1`); there is no `phi`: a value that
  joins from two blocks, as `&&` gives, is stored in a slot (measured
  2026-11-11: a `phi` is slower at `-O0`; branches in place of the slot
  stop a loop's vectorizing at `-O2`). A comparison is widened to a byte
  only when something reads it as one, not as a condition. A jump goes
  past a block that writes nothing and only jumps on, and a block no jump
  then reaches is not written; the MIR keeps both for the path checks and
  the unreachable-code warning. Division by zero and a shift count outside
  0 to width - 1 are checks lowering emits; signed `MIN / -1` is `MIN` and
  `MIN % -1` is 0, as check folds them: the writer divides by 1 and negates
  when the divisor is -1 (`body::signed_division`), unless the divisor is a
  constant other than -1.
- MIR carries the message and source span for a failed check or an explicit
  `panic`. The LLVM writer uses the signatures in `runtime_abi::symbols` to
  emit the two calls. The first writes one constant string (`panic: message`
  followed by `  - at file:line:column`) to standard error. The second exits
  with code 101.
- Values are bytes. A place is a root (a slot or an address) and steps: an
  offset, a load of an address held there, or an index times a size. Offsets
  and constant indexes add up into one `getelementptr inbounds i8`; a place
  that moves nowhere is its root's address with no line at all. A slice or
  `&str` is two words in memory, an address and a length, passed like any
  value kept in memory: the caller makes one private copy and passes its
  address, and the callee's parameter is that copy (`%a1`, no `alloca`,
  `Body::parameter_in_memory`). Lowering builds a literal, a slice, a
  range, an interface value or a call's result right where it goes when
  that place is new (`lower_into`: a `let`, an argument's copy, the
  result, a field of one of them); an assignment's value is built apart,
  as it may read its target. Strings are
  `@.str.N` globals of their exact bytes (a `&cstr` literal's include its
  zero), one per distinct bytes in a module.
- `print` and `println` are runtime calls lowering emits: one per number,
  `bool`, `&cstr`, `&str` or pointer, with the spaces and the newline
  gathered into strings between them. A struct or an array does not print
  (`check` `printable`); a program prints its fields or elements.

`peeper build [-o program] [path]` and `peeper run [path] [-- arguments...]`
work as the Go compiler's did, except that `run` takes the program's
arguments only after `--`. After checking the program, `compile::run_hosted`
looks up `main` in the entry module's top-level names. It requires a local
body for `fn main()` or `fn main() -> i32` (M0006). The native entry module
gets a C `main` that calls it and returns its result or 0. `llvm::link::link_executable`
writes each module's text to a temporary folder, compiles each with `clang -c`
and links the objects with the runtime library (`<installation>/runtime/
<target>/libpeeper_rt_v1.a`, built with `rustc` as `runtime/runtime.toml` says (read by `llvm`'s build.rs) by `llvm::runtime`,
which `scripts/build.sh` runs, so only building the compiler needs `rustc`)
and `-lm`; the program is linked beside its output and renamed into place.
Clang is the installation's own, in
`<installation>/toolchains/native/bin` (`llvm::link::tool`), never ones on the
PATH; `scripts/setup.sh` puts the CI-built pack, or an installed LLVM 23, in
`build/toolchains/native`. `build` names the program after the project or file
in the current folder; `run` links to a temporary file, runs it and exits with
its code (a signal gives 128 plus its number). `-target <name>` checks and
builds for a row of `machine::MACHINES`, the host's row otherwise: each
row is a machine's name, clang triple, pointer bits and the alignment of `i64`
and `f64` in a struct (4 on `i686-linux`, 8 elsewhere), so a new target is a new
row. Clang gets `--target=<triple>` only for a target that is not the host, and
the runtime library of each is in `<installation>/runtime/<name>`;
`scripts/build.sh` builds the host's and `i686-linux`'s, the latter when the
32-bit C library is installed. Only the Linux rows are run here; a build for
another system needs that system's C library and linker, which the toolchain
does not have. The language server checks for the host only. Not brought back
yet: managed toolchains and sysroots for cross builds, linker response files,
`-keep-gen` (`-dump ll` covers it). A project whose manifest says
`build = "lib"` is a library: `check` loads each file of its `src/`, with no
entry and no `main`, and `build`, `run` and `-interpret` refuse it;
`build = "program"`, or none, is a program.

## Cost on the hot path

- Type equality: one integer comparison. Building a type: one interner lookup,
  none for primitives.
- Declaration tables: one vector index per ask.
- Constants: folded where they are met; no separate evaluation pass.
- Interner shared by threads: one lock; measure before changing.

## Decided after review (2026-10-17)

- **decided** Untyped constants: typed at once. A literal without a suffix takes
  the type its context expects (`i32`, `f64` by default) and is checked to fit.
- **decided** Generics: checked per instance, remembered by (`DefId`, type
  arguments) so each instance is checked once. Revisit if bounds enter the
  language.
- **decided** Interner: one lock, primitives at fixed ids with no lookup. Change
  only if a large-project benchmark shows contention.

- **decided** Implicit number conversions only widen when every value of the
  source fits the target: `u8` to `i16`, `i8` to `i16`, `u8` to `u16`, `f32` to
  `f64`. `i8` to `u16`, narrowing, and integer-float conversions need `as` (the
  Go compiler also allowed `i8` to `u16`, turning -1 into 65535).
- **decided** One rule, `Types::conversion(from, to)` in `model`, says how a
  value of one type becomes another: the same type, an implicit conversion,
  a reborrow, only with `as`, or never. It returns the inner target and
  operation together. Check applies that operation once and wraps the
  result in the requested optional layers. Consumers that cannot insert
  layers use `direct_conversion`. The checker folds constant casts and
  reuses a failed conversion for cast advice. A `.*` fix checks the proposed
  read with the same rules and must leave the referenced value in place.
  (Owner, 2026-10-24; the Go compiler's `CheckCompatibility` was the idea,
  without its per-site messages or its side table of conversions.)
- **decided** `x as T` converts what converts without `as`, and between any
  two number types and from `bool` to an integer (`true` is 1); nothing else
  (no struct, no `&T` to `&mut T`, no integer to `bool`: write `x != 0`). A
  narrower integer keeps the low bits; a float rounds to nearest, ties to
  even; a float becomes an integer cut toward zero, saturated at the ends
  of its range, NaN as 0 (Rust's rule, as LLVM's plain `fptosi` gives
  poison there). Folding and LLVM agree for every width
  (`crates/check/tests/llvm_parity.rs`): `llvm` writes LLVM's own
  `sitofp`/`uitofp` and `llvm.fpto{s,u}i.sat`, which need LLVM 23 or newer
  above 128 bits (LLVM 22 crashes on the one and gives a wrong finite float
  for the other, llvm/llvm-project#189054), so the bundled toolchain is LLVM
  23 or newer, whatever clang the system has. (Owner, 2026-10-24.) Peeper
  runs only its installation's toolchain (owner, 2026-10-28).
- **decided** A number literal takes the type cast to when it can, as it
  takes any expected type, so `300 as u8` is an error, not 44. (Owner,
  2026-10-24.)
- **decided** A `&mut T` is taken where a `&T` is expected by lending it
  again as a `&` (`&m.*`), never by moving it: the `&mut` stays usable after
  the shared reference's last use, and is not written through before it.
- **decided** A binary operator has its left operand's type: the right operand
  is converted to it when that is value-safe, otherwise it is an error
  (`1i64 + 2i32` is `i64`; `1i32 + 2i64` is an error). A shift's count keeps its
  own type. A literal without a suffix takes the type its context expects, else
  `i32` or `f64`; the right operand's context is the left operand's type, and
  the left operand's is the expected result type when the operator accepts it.
  In `(1 << 8) as f64` the shift happens in `i32` and the cast converts its result.
  A floating-point operand such as `1.0 << 8` remains an error. So
  `x + 1` and `let y: i64 = 1 + x` are `i64`, and `1 + x` with nothing expected
  is `i32 + i64`, an error whose help suggests `1i64`. (Provisional: the left
  literal could later take the right operand's type instead.)
- **decided** An operation check knows will trap (division by a constant zero,
  a constant shift count below zero or at least the width) is a compile error,
  in a body as in a `const`.

- **decided** A module's name is reachable from another module (`m::Name`)
  only when it starts with an upper case letter; otherwise M0004. Names of the
  prelude (`core:global`) are in every module's scope without that rule.
- **decided** `&cstr` (a pointer to a C string) is a built-in type, so the
  prelude's `write` and `read` check.

## Open decisions

1. **Disk cache.** `TypeId` is not stable between runs, so a cached module
   interface stores types by structure. Decide with the cache;
   nothing in this design blocks it.
