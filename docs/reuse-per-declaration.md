# Design page: reuse per declaration

Status: **approved 2026-12-07; 3.1 revised the same day (spans stay file offsets).**

Start with [what was built](#9-what-was-built) for the implementation.
The earlier sections describe the original problem and design options.

## 1. The problem

A compile reuses whole modules, so one edit checks a whole module again, and
generic copies are made once per module that uses them.

- **The unit of reuse is the module.** `Checker::reuse`
  (`check/src/base/summary.rs:106`) takes a module's checks from the compile
  before only when its text is the same (`:110`) and what it read of other
  modules still holds. Otherwise `compile_module`
  (`compile/src/lib.rs:361`) checks every declaration of it again (`:371`).
  `a_body_edit_checks_only_its_module` (`compile/src/tests.rs:867`) states
  it: editing one body checks the whole module.
- **A comment is an edit.** Adding a line anywhere in a module changes its
  text, so every declaration in it is checked again, and every span after the
  line moves. Spans are offsets in the file: THIR, MIR, editor facts and the
  checker's labels all hold them (`Checker::error`,
  `check/src/base/reporting.rs:91`).
- **A module records only what it reads of other modules.** `Checker::read`
  skips its own module (`summary.rs:61`, `:69`), since it is checked again
  whole. Results are kept per module (`ModuleChecks`, `check/src/lib.rs:130`),
  diagnostics included (`Checker::report`, `reporting.rs:82`).
- **Each module makes its own copies.** Originally each checking module
  kept its own copy table and list of pending bodies, so
  `left` and `right` in `test_programs/modules/run_generics_across_modules`
  each build `Wrap<i32>`. A copy's diagnostics carry where to report them
  (`Copied::used_in`, `reported_in`, `generics/copies.rs:41`), and a module's
  check hashes the whole text of every generic it reads (`summary.rs:247`),
  because it builds copies from that text.
- **A reused function is checked again for a run.** Bodies are not kept with
  results, so a reused module's function is checked again when a constant
  runs it, and `Checker::report_from_body` (`functions/bodies.rs:56`) drops
  what that check finds again.

## 2. What stays true

- Every diagnostic, its places and its order; every fixture passes without
  blessing.
- A compile after an edit gives what a fresh compile gives
  (`an_edit_reuses_only_what_a_fresh_compile_agrees_with`,
  `compile/src/tests.rs:2190`, and the other reuse tests).
- Checking order, cycles, the copy limits of 64 and 256, and const
  evaluation behave as now.

## 3. The design

### 3.1 Positions follow their declaration

Spans stay offsets in the file, one meaning everywhere. What moves is found
in one place, the source map:

- **A place inside a declaration is owned by it.** Each checker label names
  its owner where it is made: the declaration being checked
  (`Checker::current_declaration`, the innermost frame), or the declaration
  it points into, which the site knows (a cycle's step, a copy's use,
  `Copied::used_by`). Nothing works the owner out again from an offset. A
  place outside any declaration (an import) keeps `Owner::File`. Flow and the LLVM writer already locate MIR through
  the body's declaration.
- **A kept result remembers where its declaration started** when it was
  checked. The source map holds each declaration's shift since then, and
  `locate_in_declaration` adds it. In a fresh compile every shift is 0; after
  a comment above a function, its kept diagnostics, facts and debug lines
  move with it.

Counting bytes from the declaration start was rejected: inside the checker a
tree span and a THIR span would both be `Span` with two meanings. Hopper
(`../peeper-next`) keeps token indices counted in each body and finds a
place through the body's current tokens (`check/src/body.rs:105`,
`compiler/src/lib.rs:552`), so even a comment inside a body changes nothing;
that needs token positions in every phase's storage, a step of its own if a
comment inside a body ever matters. Here such a comment checks that one
declaration again.

### 3.2 A result per declaration, with its reads

The sketch below records the original proposal. The implementation in
[part 3](#part-3-copies-as-results-of-their-own) compares loan summaries
in the driver. [Part 4](#part-4-bodies-kept-with-their-results) explains
why a function's text alone cannot validate a compile-time run.

```text
DeclarationResult { text: u64, start: u32, reads: [(Read, u64)], checked, diagnostics, body }
Read  Name(owner, name) | Names(owner) | Declaration(DefId) | Loans(DefId) | Body(DefId)
```

- `text` hashes the declaration's own text, so a comment outside it, or a
  line added above it, changes nothing.
- `reads` records each lookup and each declaration it read, in its own module
  too, with the fingerprint it found. `Declaration(def)` is the face others
  see: its type or signature, a constant's value, a function's loans. A
  generic's face no longer includes its text (3.3). The original
  `Body(def)` fingerprint covered only the function's text.
- `checked` is the type, signature or constant. The function's `body` keeps
  its diagnostics and MIR so a run of a reused function needs no new check
  (3.4). [editor-facts-kept.md](editor-facts-kept.md) covers the editor's facts.

A result is reused when its text and every read's fingerprint are the same.
The session keeps results by `DefId` in `Results`; `ModuleChecks` and
`Checker::reuse` go. A declaration is checked again only when it changed or
something it read did; its readers follow when its face changed.

#### Plan for part 2

Reads are recorded only in a session that gives each compile's results to
the next (`compile::Results::reusable`). The language server also requests
editor facts with `observe::<Index>()`. A fresh editor check can request facts alone.
`peeper build` and `peeper check` request neither.

**What is kept moves from the module to the declaration.** Reuse happens
only in a session that keeps `Results` (the editor, the tests); a CLI build
starts fresh.

| Kept per module today | In part 2 |
| --- | --- |
| `ModuleChecks::file` (`check/src/lib.rs:132`), compared whole (`summary.rs:110`) | each result's `text`: the hash of its declaration's own text, and `start`, where it began |
| `found`: each slot's type or constant (`base/found.rs:20`) | each result's `checked` |
| `reads`, by module path, of other modules only (`lib.rs:144`) | each result's `reads`, of every module, its own too |
| `summary`, the fingerprints others read (`summary.rs:179`) | deleted: a read's fingerprint is worked out when asked, a name from the current scope, a declaration's face from its current result |
| `const_body_dependencies`, module paths (`lib.rs:140`) | `Body(def)` reads |
| `diagnostics` (`lib.rs:146`) | Each result owns its diagnostics. A copy's diagnostics stay with its caller until part 3. |
| `ModuleResults::loan_summaries` (`compile/src/lib.rs:100`) | each function's result |
| `reused` | each result's, until part 4 removes its last reader |
| `resolution`: the module's imports | stays: a changed import list drops the kept table, as `resolution_changed` does now (`compile/src/lib.rs:228`) |
| `TableWork` (copies, conformance) | stays per module until part 3; `read_types` becomes each result's |

**Which check owns a read.** In a reusable session, `Tracking` records
dependencies under the active result, including reads within the same module. If checking
`A` requests `B`, then `A` records a dependency on `B` and `B` records
its own reads. A diagnostic label still points to the source it describes.

**Name lookups.** If `Size` uses `Count` from the prelude, declaring a
local `Count` in the module changes what `Size` reads. The
[resolver](../crates/resolve/src/lib.rs) reports both the module miss and the
prelude hit. [Incremental checking](../crates/driver/compile/src/incremental/tracking.rs)
stores a declaration by its stable slot and a miss, import or enum case
by spelling. Suggestions and alias selection depend on the whole set of
names. Validation uses `resolve::untracked` to query the same scopes without
recording new dependencies.

**Two results for a function.** Its signature is one result
(`check_once`, `found.rs:135`), like a type or a constant; its body is
another (`check_body`, then lowering and flow in the session).
`Tables::checking`, the module whose work is running (`lib.rs:51`),
becomes the result being built: a declaration, and for a function whether
its signature or its body. `check_once` already switches it for a
declaration checked on demand (`found.rs:155`); a copy does not switch it.

**What a caller uses.** The checker compares a function's signature. The
driver also compares the borrowing effects that flow computed for its
body. A constant that runs the function needs the body itself.

**Deciding reuse.** The previous compile's reads determine which results
can be restored before checking the module.

1. The kept results of the module (types, signatures, constants, bodies)
   and the reads among them make a graph. A read of another module names
   an earlier one, settled already.
2. Results that read each other form a group, and groups are settled
   readers last, so all a group reads is settled before it. Types that
   point to each other (`struct A { b: *B }`, `struct B { a: *A }`) are no
   cycle in the language, a pointer having a fixed size, but each one's
   result reads the other's face (`read_types` follows pointers,
   `found.rs:199`): a cycle of reads with no error. They are a group, as
   bodies that call each other are.
3. `restore_unaffected` validates groups whose dependencies are available.
   It leaves the readers of changed results for the normal module walk.
4. The module walk checks types first, then visits declarations in source
   order. Before checking a waiting reader, it tests whether earlier work
   has restored the inputs needed to reuse it. The checker validates each
   group's inputs at most once. A group that reported a cycle must be
   checked again.

An edit can introduce a dependency absent from the old graph. Starting
new checks in the old graph's order could change which declaration first
entered a cycle and where the error appeared.

**Reads and fingerprints.** Once the module finishes, the checker hashes
the answer to each lookup and the type, signature or value used for each
declaration. A failed generic copy has no reusable fingerprint. Its caller
must check again so the error refers to the current use. A body read
requires the concrete body to have been restored.

For a function signature, the checker hashes the attributes and the text
through the opening brace, or the whole declaration when there is no body.
This catches the addition or removal of a body. The body's own check uses
the whole declaration, including the implementation.

**Moving places.** Each kept result records where its declaration and
any declaration containing a label, fix or generic use began. A missing
declaration prevents reuse. After validation, `Reuse::reuse_result`
calculates how far each declaration moved. `Tables::restore_result` applies
those shifts to diagnostics and generic uses. The editor index applies the
same shifts to its facts. Shifting in the source map would also move positions
that a fresh check already recorded at their new offsets.

Adding spaces between `fn` and `Take` moves the name while the declaration
still starts at the same byte. A result that points there also hashes the
function signature, so the checker refreshes the label. A caller with no
such position can still reuse its result. For other kinds of declaration,
the hash covers the whole declaration.

**Tests.** `checked_modules` (`compile/src/tests.rs:813`) lists checked
modules, and 37 asserts compare such lists; they list declarations
instead. New tests: a body edit checks one declaration; a comment between
declarations checks none; a comment inside a body checks that one; a
moved declaration's error is shown at its new line.

**Pieces, each with every test passing:**
1. Reads and results per declaration, and reuse decided per declaration;
   module reuse and the module summary deleted. Reads are not recorded
   ahead of this: a field with no reader yet is not added. Measured before
   and after: instructions and memory.
2. Places moved with their declaration (built with piece 1: the reuse
   test cannot pass without it).

### 3.3 A copy is a result of its own

A copy is keyed by its `DeclarationCopy`, made once for the program, and
kept like a declaration: its reads are the generic's text and what its
arguments' types give. The copy owns its diagnostics. Gathering shows
each once, labeled at the first live use in program order (target page,
open question 1). The copy table and pending bodies belong to the
compile. Each copy reads its generic's text directly.

#### Plan for part 3

**Original design, per module** (`check/src/generics/copies.rs`). A copy
is made the first time a module uses it. That module keeps its type,
nesting, uses, pending bodies and expansion limits in `TableWork`. Its
check's diagnostics move to the user's module with a label at the use
(`report_from_copy`, `:380`), and a repeat in that module is dropped:
the first reporter wins, so the order of checking decides which shows.
Each using module builds the copy's body again (`builder`,
`compile/src/session.rs`) and
writes it, `linkonce_odr` (`llvm/src/body.rs:110`).

**After, once per program:**

- **A result of its own.** `Checking` names a `DeclarationCopy`, not a
  `DefId`: a declaration's result is the copy with no arguments, a copy's
  is the copy itself, for its signature or type and for its body. A
  `Declaration` read names a copy the same way, so a user reads the face
  of the copy it uses.
- **What a copy reads.** Its own text fingerprint covers the generic's
  source. It records what its check looks up, including argument types.
- **Made once, kept with its first user's module.** The tables keep one
  `copies` map for the session. A copy's kept result is stored with the
  module whose check made it first, so that module's settling pass settles
  it in the groups of its reads: a copy and a type it holds that holds the
  copy (`struct Node { next: *Wrap<Node> }`) read each other and are one
  group. Its arguments come from modules before that one, or from it.
- **The copy owns its diagnostics.** They stay with the copy's result
  without a use label. Each use is recorded with the user's result
  (the copy and where it is used). Gathering adds one label, "in `X`, the
  copy made here", at the first use in program order, so the order of
  checking cannot change it (target page, 4.4 and open question 1).
  `report_from_copy`, `Copied::used_by`, `used_at`, `reported_in` and
  `made_for` go; so does gathering's rule for a copy's repeat, there being
  none.
- **Limits for copies made in this compile.** A pending body can run
  after its caller has left the stack. Each copy therefore keeps its
  expansion chain (`depth`, `parent`, `root`). [Generic expansion](generics.md)
  limits a branch to 64 copies of one declaration and 256 copies in total.
  An interrupted check may have a signature without a body or an error
  specific to the original chain. It stays available to later importers
  in this compile. The next compile must request it again.
- **One body, written in each calling module.** The session builds a
  copy's body once. LLVM looks up its MIR and writes it `linkonce_odr`
  in each module that needs it.
- `deferred_signatures` and `open_part_types` become the session's
  tables too, keyed by the copy.

**Measures.** Copies of `Wrap<i32>` in `run_generics_across_modules`: 2
to 1. Editing a generic's body checks its copies again, not every module
that calls it. Tests: one copy made for two modules; its error shown once,
at the first use, whichever module is checked first; an edit of a
generic's body checks the copies, not their users, while their faces are
the same; the endless-copies fixtures report as now.

**Pieces:** 1. `Checking` and `Read` name copies, with 2, which reads
them: a respelling alone has no reader. 2. One copy table and copy
results, diagnostics at the first use. 3. One body per copy, written in
each calling module.

### 3.4 Bodies kept with their results

A function's result keeps its MIR (the session's `Arc`). A run of a reused
function uses it, so nothing is checked twice, and
`Checker::report_from_body`'s rule for reused modules goes. Debug types are
kept by type with the fingerprint of the type they describe, so an edited
struct, which keeps its `TypeId`, gets new ones.

#### Plan for part 4

**Today.** A compile keeps no MIR: the session's bodies
(`Session::builds`, `compile/src/session.rs`) live for one compile, and the
results keep only each function's loan summary (`ModuleResults`,
`compile/src/lib.rs:149`). A run at compile time asks the session for each
callee's MIR (`Session::evaluate`, `:311`); one whose body result was reused
has none, so it is checked, lowered and flow-checked again (`build`), and
what that finds again is dropped (`Checker::drop_reported_again`,
`check/src/functions/bodies.rs:61`).

**After.**

- **A body result keeps its MIR** (the session's `Arc<mir::Body>`), next
  to its loan summary, both in `ModuleResults`. Settling a reused body puts
  its MIR in the session's bodies, so a run finds it and nothing is
  checked twice. `drop_reported_again` goes. Only a session that keeps
  results keeps MIR (`Results::reusable`); a CLI compile keeps none.
- **Kept MIR names no debug type** (3.5): the language server makes none,
  so nothing goes stale when a struct is edited in place.
- A reused body is still not handed to the output: the editor writes no
  machine code, and a CLI compile reuses nothing.

**Measures.** Bodies checked again for a run of a reused function: one per
run, to none. Rules about what a check reports twice: 1
(`drop_reported_again`) to 0. Tests: a constant whose run calls a function
of a reused module checks no body again.

**One piece**, after 3.5.

### 3.5 Debug types only for a debugger

**Today.** Every compile lowers each function's debug types, the
editor's, the playground's, `peeper check`'s and a release build's too,
though only the LLVM writer reads them, and only in a debug build. Kept
MIR (part 4) would name ids in a debug-type table that does not outlive
its compile.

**After.** MIR keeps its debug fields. A debug build alone gives lowering
the compile's debug-type table (`compile::run`'s `debug_info`); without
one, `Slot::debug_type` and `Body::result_debug_type` are `None`, which
already means "a debugger does not show it", as in a constant. Scopes are
recorded everywhere: copying the current scope's id costs nothing to
speak of, and a scope that is always true asks no reader to know where it
was filled. The language server makes no debug types, so the MIR it keeps
names none.

**Measured** (`scripts/bench-instructions.py`, instructions of one compile
of the benchmark; every fixture's LLVM text unchanged in each):

| | Debug build | Release build | MIR instruction |
| --- | --- | --- | --- |
| Before | 4,381M | 3,067M | 104 bytes |
| **Debug types only in a debug build** (built) | 4,375M (-0.1%) | 3,059M (-0.25%) | 104 bytes |
| Debug info out of MIR, per body, scopes as change points | 4,477M (+2.2%) | 3,059M | 96 bytes |
| Debug info out of MIR, one store per compile, a scope per instruction | 4,405M (+0.5%) | 3,054M | 96 bytes |

**Rejected:**

- *Debug info out of MIR.* Five lists and an `Arc` per body cost 65M
  of the 96M; one store per compile, copied into each batch of the LLVM
  writer, left +0.5% in the default build, for 8 bytes an instruction.
  A scope stored with its instruction also moves with it through any
  later MIR pass, and any backend reads it with no plumbing.
- *Scopes worked out from spans.* At a block's closing brace lowering
  puts a variable's end in the inner scope on one path and the outer on
  another; any span rule changes debug locations (6% of instructions with
  the brace inside the block, 24% without).
- *Debug types per body* (as Hopper builds them in its backend, from
  language types MIR here does not name): +14.6% in a debug build of a
  struct-heavy variant, before merging.
- *Debug markers among the instructions* (Zig's and Swift's IR): each
  `flow` pass and the interpreter would skip a kind only the writer reads.

## 4. What this deletes

- `Checker::reuse`, `ModuleChecks` and the per-module summary.
- The per-module copy tables, `Copied::used_in` and `reported_in`, and
  hashing a generic's text into its readers.
- The rule in `Checker::report_from_body`.
- The fixture `run_generics_across_modules` stays as a test of one copy.

## 5. Hard cases

- **A type that needs a function's result** (target page, 4.3). `Width`
  records `Body(twice)`; editing `twice`'s body checks `Width` again, then
  `Row`, then its readers. A comment in `twice` changes nothing.
- **Cycles.** `const A = B; const B = A` is found on the session's stack, as
  now; neither result is kept.
- **A name that appears.** A declaration that looked up `x` and found
  nothing recorded `Name(module, x)` as `None`; declaring `x` changes it.
- **A declaration removed or renamed.** Its id is never reused;
  readers that read it find no fingerprint and are checked again.
- **Two declarations of one name.** Both keep their slots; the
  error is the module's, `Owner::File`, found when names are gathered.
- **A copy's errors and the use that shows them.** The first use in program
  order can change with an edit elsewhere; the label is picked at gathering,
  so the copy's result does not change.
- **A struct edited in place.** Its `TypeId` stays; its face changes, so its
  readers are checked again and their MIR and debug types are made again.

## 6. Measures

| | Before | Target |
| --- | --- | --- |
| Declarations checked again after editing one function body | every one in its module | that one, and those whose reads changed |
| Declarations checked again after adding a comment between declarations | every one in its module | 0 |
| … inside a function body | every one in its module | that one |
| Copies of `Wrap<i32>` in `run_generics_across_modules` | 2 (`left`, `right`) | 1 |
| Rules about which check reports | 1 (`report_from_body`) | 0 |

Measured with compile tests that count checked declarations, not modules.

## 7. How it is checked

- Every fixture passes without blessing.
- The reuse tests in `compile/src/tests.rs` count declarations instead of
  modules; new ones: a body edit checks one declaration, a comment checks
  none, a moved declaration keeps its diagnostics at the right line, a copy
  is made once and reports once.
- `an_edit_reuses_only_what_a_fresh_compile_agrees_with` stays, and the
  language-server comparison over the fixtures.
- The compile benchmark before and after each part: recording reads per
  declaration costs time and memory.

## 8. Order

1. **Places owned by their declaration.** Every checker label inside a
   declaration is owned by it; the output stays the same.
2. **A result per declaration, with its reads**, and the shift in the
   source map. Deletes module reuse.
3. **Copies as results of their own.** One copy per program.
4. **Bodies kept with their results.** Deletes the reused-module rule.

Each part keeps every test passing and stops for review.

## 9. What was built

A standalone compile keeps the declarations, diagnostics and generic uses
in each [module check](../crates/check/src/lib.rs). It tracks readers of
unfinished constants because a failed value can invalidate other results
during the same compile.

For `Results::reusable()`, the session supplies a
[dependency consumer](../crates/check/src/dependencies.rs).
The checker reports what it used during the same walk.
[Tracking](../crates/driver/compile/src/incremental/tracking.rs) decides which reads
to retain. For example, reading a return type `&I` records a dependency on
`I` for the next edit. It does not read pending method constraints during
the current compile. Only using the methods does that.

The checker owns the contents of a semantic result. It identifies the
source declarations behind labels, edits and generic uses. A cycle or
failed copy needs a fresh check. The driver compares the remaining
inputs and asks the [checker](../crates/check/src/core/results.rs) to
restore each validated group in declaration-before-body order.

At handoff, the [driver](../crates/driver/compile/src/incremental.rs) pairs each
reached module's checks with its dependency snapshot and built functions.
Loan summaries are shared across modules. An unchanged program can return
immediately. An edit requires validating each affected group. A module
the program no longer reaches keeps its ID and drops its results.

[Editor facts](editor-facts-kept.md) can be enabled independently with
`observe::<Index>()`. A first request for facts needs a new check when the
previous compile did not collect them.

### Part 2 (results per declaration)

| | Before | After |
| --- | --- | --- |
| Functions checked again after editing one body | every one in its module | that one (`a_body_edit_checks_only_its_declaration`) |
| … after a comment between declarations | every one in its module | none (`a_comment_between_declarations_checks_none`) |
| … after a comment inside a body | every one in its module | that one |
| Instructions of one fresh compile (`scripts/bench-instructions.py`) | 4,478.5M | 4,360.4M: the module summary is gone, and a fresh compile records no reads |
| Peak memory of one benchmark compile | 283 MB | 262 MB |

With reads recorded, as the language server does, the same compile took
4,817.1M instructions and 299 MB. Most of that is recording which names
each function looks up, chiefly each parameter and local, whose name a
type must not take.

Found while building, and fixed:

- A body read neither its signature nor the types it names; a struct
  field edit did not reach a generic body (`check_body`).
- A declaration's text missed its attributes: deleting a declaration moved
  its `#[extern]` onto the next one (`text_fingerprint`).
- `check_in_constant` counted every error reported while a value was
  checked, another declaration's checked on the way too, so the order of
  checking decided whether a value ran. It counts the result's own, and a
  value of invalid type is not run.
- Gathering drops a duplicate diagnostic when a copy only adds locations
  to an error already reported by its generic declaration.

Later, to make recording cheaper for the editor, each measured in editor
mode:

- fingerprint a read when it is made where its answer is known (a lookup
  that finds nothing), not again at the module's end;
- give each name a number once per compile, so a read stores no text;
- one read of a module's type names for a function in place of one per
  parameter: cheaper but coarser, adding any type would check the
  module's functions again (the owner's call).

### Part 3 (copies as results of their own)

| | Before | After |
| --- | --- | --- |
| Checks of `Wrap<i32>` used by two modules | 2 | 1 (`a_copy_used_by_two_modules_is_made_once`) |
| Callers checked again after a generic body edit with unchanged loans | every module that calls it | the first caller only (`a_generic_body_edit_checks_its_copies_not_their_users`) |
| Fixture output | | unchanged |
| Instructions of one fresh compile | 4,360.4M | 4,380.9M (+0.5%) |
| Peak memory | 262 MB | 267 MB |

Built as planned, with these differences:

- **Made on demand.** Making a function copy checks its signature and
  schedules its body. Reuse keeps them in one group. If either changes,
  the first caller that still needs the copy requests it again. Restoring
  the signature alone could schedule work after the last caller was removed.
  `Tables::instance_module` returns the source module for a declaration
  and the module that made or restored a copy for this compile. A copy
  known only to the previous compile has no current owner.
- **Loans belong to the concrete body.** The driver records each function
  named in the caller's MIR once, including each copy's arguments. These edges
  survive a borrow error so undo can clear it. The [driver](../crates/driver/compile/src/incremental.rs) orders
  them together with the declaration reads supplied by the checker.
  Before validating a waiting caller, `compile_module` builds copies
  requested by earlier checks. An ordinary body in a group of its own
  can wait for a later callee's summary if the checker has already
  validated its inputs. `Session::defer` queues callers and subsequent
  output in source order. The driver sorts only the waiting callers'
  queue positions so it can compare summaries in dependency order.
  If a constant already needed a waiting body, that new result stands.
  A changed or still missing summary requires a rebuild. Copies and
  groups of several results rebuild immediately when an outside callee
  is pending.
- **Diagnostics and generic uses serve different purposes.** Each module's
  `Diagnostics` keeps messages in emission order and indexes them by check.
  A `GenericUse` records where a check required a copy or an open type,
  even when it produced no message. Reuse keeps both independently.
  `ModuleChecks::live_diagnostics` follows uses from current declarations
  through signatures and bodies. A copy can encounter a different runtime
  variable in the same invalid initializer. If the declaration's own check
  reports the same error at that place, its diagnostic stands for all copies.
  Two written calls can fail at the same place in a signature. Each keeps
  its own call label. A copy reports a shared signature error at the first
  live use that the caller's own check did not already cover. It adds
  nothing when no such use remains. A concrete field
  can inherit its open parent's site while keeping its own copy name.
- **Open types share their inputs with each reader.** For `type N<T> i32`,
  a saved signature containing `[1]N<T>` needs the definition of `N<T>`
  when checking a new body. The open check itself lasts one compile.
  Its reader inherits its dependencies and records `Read::Projection` so
  reuse can restore that exact definition once the dependencies still hold.
- **A false `where` is each caller's error.** The copy's check keeps which
  constraints are false (`Copied::false_constraints`) and reports nothing;
  each use reports them at the call, primary there (`use_copy`). A copy
  with an invalid signature must be made again. A checked body can keep
  its diagnostics even if it cannot run.
- **A copy reads its arguments' types,** a value argument's too.
- **The generic's face no longer hashes its whole text**: its copies'
  results do.
- **One body per copy, written into each module that calls it.** LLVM
  drops an unused `linkonce_odr` function. While naming functions,
  `FunctionQueue::add` looks up checked copies built in other modules
  and defines them once per calling module, including transitive calls.
  The interpreter and dumps receive each checked body once. Only a THIR
  dump keeps its checked tree until delivery.
- **Each active frame names its result.** `Tables::building` reads the
  top frame. A cycle belongs to its first frame's result, so a cycle
  through a copy is labeled at the copy's use.

### Part 4 (bodies kept with their results)

Each module keeps one `session::Built` per concrete function. Its MIR
and the calls used to check reuse move together to the next compile.
After an error the calls remain even when the MIR cannot run. Constants
that reach a rejected body follow its saved calls for invalidation only.
This lets an edit to a nested callee make the constant runnable again.

For example, suppose `const K = Read();` and `Read` returns `Input`.
Editing `Input` can change `K` without changing a character in `Read`.
`Session::evaluate` passes the concrete functions it reached to
`Tracking::record_run_bodies`. The session keeps each body in the same
dependency graph as declarations. If a body had to be rebuilt, or depends
on the constant being validated, the run must be checked again.

All modules share the program's loan summaries in `loans::Analysis`. The previous
summaries remain available while later modules validate their own calls.
`Session::build` asserts that no body is built twice in a compile, which
`a_run_of_a_reused_body_checks_nothing_again` would trip without the kept
MIR. A compile no other follows keeps no bodies, as before. The language
server makes no debug types (3.5), so the MIR it keeps names none.

| | Before | After |
| --- | --- | --- |
| Bodies checked again for a run of a reused function | one per run | none |
| Rules about what a check reports twice | 1 (`drop_reported_again`) | 0 |

Not measured: the language server's memory with the kept MIR.

