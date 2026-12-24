# Todo: everything except language features

Compiler cleanup priorities reviewed locally on 2026-12-24 against `2e9ccb70`. Other entries,
including GitHub and release status, retain the 2026-12-15 snapshot at
`f17a7c17`. **Seen** means reproduced on that build unless dated otherwise.
New language features stay outside this backlog.

Use the [architecture checklist](architecture-report.localplan.md#architecture-checklist)
for compiler progress and [work order](architecture-report.localplan.md#work-order)
for dependencies. Step 22a landed in `77fd3512`. It covers generic loan
reads and complete callee groups.
The [result ownership review](architecture-report.localplan.md#declaration-result-review)
is complete. The [body validity fix](architecture-report.localplan.md#body-validity-verification)
landed in `70ac2fa3`. Shared parameter order and signature recovery are
[verified locally](architecture-report.localplan.md#signature-recovery-verification)
and committed in `33449377`.

## 1. Compiler bugs

- [x] [Fix reuse after a fresh load drops a module](architecture-report.localplan.md#fresh-reload-panic).
      Committed locally in `2d9fc935`. Valid and invalid reloads match
      a clean compile.

- [x] [18.1. Decide body validity once](architecture-report.localplan.md#body-validity-verification).
      `70ac2fa3`. A skipped call preserves the caller's borrow error in
      both declaration orders. Failed required constants block lowering
      even when unused. Imported copies check their own diagnostics.
- [x] [18.2 and 12. Preserve known types and share parameter order](architecture-report.localplan.md#signature-recovery-verification).
      Verified local and imported calls, edits, hover and completion.
      MIR, native and interpreter results agree with `70ac2fa3` on i686
      and x86-64. Committed in `33449377`.
- [x] [18.3. One result per declaration](architecture-report.localplan.md#declaration-storage-verification).
      Committed in `cbd609dd`. One active stack. Checker root
      372 → 331 lines, `Tables` 14 → 13 fields, slots 40 → 32 bytes.
- [x] [19. Report only live uses](architecture-report.localplan.md#live-generic-diagnostics).
      Committed in `37df927e`. Removing the
      final caller clears errors even in nested and recursive copies.
      Tied labels, multiple importers and shared open types covered.
      Checker root 331 → 323 lines. See 22d for the cycle checks.
  - [x] [Separate diagnostics from generic uses](architecture-report.localplan.md#diagnostics-and-generic-uses).
        Signed `ace37032`. No index
        readers outside reporting. Checker root 323 → 320 lines. Measured
        instruction changes from −0.39% to +0.56%.
  - [ ] [Open and concrete signature errors](architecture-report.localplan.md#alias-identity-before-migration).
        When a wrapper calls `G::<bool, V>` and `G<T, U>` returns `range[T]`,
        both checks report the same error. Confirmed without aliases on both builds.
- [x] [20. Checker requests](architecture-report.localplan.md#checker-requests).
      Signed `20fb9dbb` and `5d9b203d`. Direct calls and interface methods share
      the same request rules. Constants wait for unresolved operations
      and report required reads. Known pointer comparisons still work.
  - [x] [Simplicity review](architecture-report.localplan.md#checker-simplicity-review).
        Repeated reads report once. Distinct failures and nested copy labels
        survive. Shared root construction, simplified constraints, THIR
        children, frame reads and builtin lookup. 336 Rust tests and 263
        source programs passed. Checker root unchanged at 320 lines.
  - [x] [Empty THIR blocks](architecture-report.localplan.md#empty-thir-blocks).
        One constructor replaces five copies of the defaults. Verified
        scope boundaries and identical compiler output on both widths.
        336 Rust tests and 301 source programs passed. Signed `09e1738c`.
  - [ ] Follow up on known branches through references and indexed ranges.
  - [ ] Retain operands of unresolved indexes and method selectors.
- [-] [21. Body scheduling](architecture-report.localplan.md#reducing-the-checker-root).
  - [x] Reviewed [reuse at the nesting limit](architecture-report.localplan.md#reuse-at-the-nesting-limit).
        Reproduced missing and stale errors on the signed build.
  - [x] [Interrupted generic bodies](architecture-report.localplan.md#interrupted-generic-bodies).
        Independent callers keep their body checks across cutoffs, imports
        and edits. All five regressions failed before and now pass.
        341 Rust tests and 247 programs passed. Signed locally in `45cee36a`.
        Repeated independent failures still incur a scan of earlier uses.
  - [x] [Measured shared function bodies](architecture-report.localplan.md#compile-time-parameters-and-shared-code).
        Compared constraints, borrow effects, editor answers and imported
        code on `45cee36a`. Compiler unchanged. Keep the body visible to LLVM.
  - [x] [Broader parameter checks](architecture-report.localplan.md#broader-parameter-checks).
        Checked 92 programs across seven targets. Separate borrow decisions
        retained errors in the limited MIR experiment. Warnings still differ.
  - [x] [17. Share one body for equivalent alias arguments](architecture-report.localplan.md#alias-identity-before-migration).
        `c7a92395`. `Meters` and `i32` share one linked function and one
        body error. [Outer aliases](architecture-report.localplan.md#outer-alias-resolution)
        keep their names in errors and explicit generic hover (`7f098e7f`). Verified
        32 levels of nesting, edits, undo, 312 Rust tests, 115 programs
        and WebAssembly. [Simplification](architecture-report.localplan.md#alias-simplicity-review)
        saved 50 net checker lines. Outer alias resolution saved three more.
        Against `45cee36a`, repeating one alias 128 times still costs 2.20%
        more CLI and 5.64% more editor instructions. Using 128 aliases of
        one type costs 43.11% and 34.11% less.
  - [x] [Give aliases one owner](architecture-report.localplan.md#alias-ownership).
        `4c5b7835`. The type system owns identity, displayed
        names and alias declaration lookup. Explicit lookups in lowering fell
        from 58 to four. Passed 344 Rust tests, 275 programs and WebAssembly.
        The current 22d review also covers imported alias cycle labels.
  - [x] [Test sharing on unchanged source](architecture-report.localplan.md#parameter-review-on-unchanged-source).
        All 794 comparisons matched diagnostics and execution where valid.
        Reject merging finished bodies. All checks still ran, debug lines
        depended on call order and extracting a helper prevented sharing.
  - [x] [Test positional constructors](architecture-report.localplan.md#positional-constructors).
        `new(i32, 38)` and `create(Player, values...)` work in the demo.
        Keep field placement correct across equal-sized records.
  - [x] [Test sharing during lowering](architecture-report.localplan.md#lowering-experiment).
        Direct and delegated calls shared. Matching numeric values made
        emitted body counts depend on call order. Keep the compiler unchanged.
  - [x] [Test the origin of folded arguments](architecture-report.localplan.md#constant-origin-experiment).
        One emitted body in both call orders. Reject the trial. Replacing
        constants too early made valid shifts and range spreads exceed
        the evaluation limit during builds. Production is unchanged.
  - [x] [Test sharing only during code emission](architecture-report.localplan.md#code-sharing-at-emission).
        All three evaluation limits match. The generated 1,024-value
        example took 54% less build time in paired runs. Checking still
        produced 1,024 bodies. Large functions and repeated copies keep
        the original path. Only an isolated compiler changed.
  - [-] [Test compile-time reflection](architecture-report.localplan.md#compile-time-reflection-with-one-body).
        Stopped by owner. Keep positional type inputs separate from constant values.
  - [ ] [Review parameter rules and migration](architecture-report.localplan.md#parameter-decisions-before-scheduling).
        Keep generic specialization separate from passing a type.
        Require plain checks, dumps, editor and builds to agree.
        Track [open types, layout, reuse and delivery](architecture-report.localplan.md#remaining-risks-and-acceptance-checks)
        separately. No compiler or library change approved.
  - [ ] Decide how to count completed copies before moving body scheduling
        to the driver. Growing a cached chain can still hide a limit error.
        Compare fresh, edits, unchanged saves and undo at 64 and 256.
- [ ] [Range spread with a loop exit](architecture-report.localplan.md#signature-recovery-verification).
      Separately evaluating a length can lower a jump without the enclosing
      loop. Reproduced at `70ac2fa3`. Preserve valid array spreads.
- [ ] [22e. Keep waiting MIR out of output](architecture-report.localplan.md#publication-after-flow).
      Two functions reach the output callback before flow rejects them.
      Preserve delivery order and avoid buffering when output is off.
- [-] [22b. Validate borrows in constants](architecture-report.localplan.md#step-22b-review)
      when a callee can call the enclosing function. The compiler can accept
      a bad write or reject a safe reference. The [private check](architecture-report.localplan.md#private-evaluation-experiment)
      lost an error and was removed. Validate the selected copy privately
      in the same compile, including nested errors and dependent uses.
  - [ ] Resolve skipped cycles that require a borrow summary. A call
        taking `&mut &i32` can still force the reader too early in three
        orders. Preserve both errors in `negative_skipped_call_store`.
- [x] [22c. Invalidate dependent constants](architecture-report.localplan.md#transitive-constant-reads)
      when a function's inputs change. Verified both directions, nested constants
      and undo. Committed locally in `878ae602`.
  - [x] Preserve [callers before the callee](architecture-report.localplan.md#callers-before-the-callee).
        A body edit with unchanged borrowing effects now rebuilds one function
        in either order. Changed stores still report errors. Committed in `878ae602`.
  - [x] [Store each waiting caller once and share copy lookup](architecture-report.localplan.md#waiting-callers-and-copy-lookup).
        Verified order with a constant between callers. Measured both editor
        checks and output. Committed in `878ae602`.
  - [x] [Simplify dependency recording](architecture-report.localplan.md#dependency-recording-cleanup).
        One generic copy lookup per comparison, no temporary attribute list
        and three fewer methods. Verified editor and output paths in `cab650f4`.
- [x] [Remove the checker's catch-all module](architecture-report.localplan.md#checker-module-ownership).
      Reuse, editor facts, constant checks and local bindings have named
      owners. Committed locally in `96f3a586`. Independent switches remain separate.
- [x] [22d. Keep cycle errors stable](architecture-report.localplan.md#constant-cycles-and-declaration-order)
      across declaration order and unchanged saves for ordinary calls.
      Reject required runtime input and defer generic constants.
  - [x] Match fresh checks on unrelated edits, close, undo, earlier readers,
        `Loop` and imported alias cycles. Committed in `878ae602`.
  - [x] Reproduce the false cycle in three of six orders on `96f3a586`.
        Check both branches with and without a reference store. Measure baseline.
  - [x] Confirm the split with [22b](architecture-report.localplan.md#active-declaration-loans).
        Keep T0037 for a possible store even when this call skips it.
  - [x] Accept `Pick(false)` in all six orders when the skipped call needs
        no early borrow information. Reject the executed cycle. Verified
        fresh, edit and undo. Uncommitted on `96f3a586`.
- [x] **Reject returned local addresses** through a borrow, an indexed write
      or a local variable (#241–243, `8104f661`). See [scope and limits](returned-local-addresses.localplan.md).
      Related work on #93 and unsafe provenance stays separate.
- [x] **Skip a loop known never to run in a generic constant** (#247,
      `0d10f1a5`). The check also stops after a block exits in `e16bccfb`.
- [x] **Report a shared generic error once.** At `77fd3512` a bad assignment
      in `Flag<T>` called with `bool` and `i32` gives one T0001. Each copy is
      still checked. [Step 19](architecture-report.localplan.md#live-generic-diagnostics)
      clears stale labels when the last caller disappears.
- [ ] **An import's alias leaks to other modules.** Seen: after
      `import "app:x" as Inner;` in `lib`, another module can call
      `lib::Inner::Hello()`. Only uppercase aliases leak.
- [ ] **`range[…]` is recognized in two places, which already differ** (#249).
      From the issue.

## 2. Editor

- [ ] **Finish rename safety** ([step 28](architecture-report.localplan.md#editor-lowering-and-measurement)). Recheck the remaining cases.
  - [x] Refuse renaming a variable or parameter to a visible type, including `i32` (`4d023d68`).
  - [ ] A type renamed to a name used for a type parameter or variable elsewhere.
  - [ ] `self`
  - [ ] `main`
  - [ ] A method that implements an interface.
- [ ] **Names in an array return length are not found** (#244). From the issue.
- [ ] **A call with a missing `const` argument loses hover and references for
      the ones it has** (#245). From the issue.
- [ ] **A formatter:** `peeper fmt` and formatting in the editor. Neither
      exists. Four style questions wait for the owner in
      `formatter.localplan.md`: line width, joining broken lists, files with
      syntax errors, and the remaining style rules.
- [ ] **Struct literal completion** (#134). The issue shows the old
      `Type.{ }` syntax. Update it to `Type::{ }` first.
- [ ] **Completion that adds the missing import** (#74).

## 3. Toolchain, CI and releases

- [ ] **Move to the newest LLVM.** The weekly check can do it once `main` is
      pushed: run it, then merge the pull request it opens.
- [ ] **ARM Macs stay on LLVM 23.1.5.** LLVM 23.1.6 to 23.1.8 have no file for
      them. If that does not change, build it here, as for Intel Macs.
- [ ] **Make a new release.** The latest is `v0.3.1`, from 2026-11-03.
- [ ] **Merge or close two dependency updates.** #235 (Rust crates) and #202
      (the GitHub app token action) both pass CI. #202 also removes a warning
      about the old Node.js 20.
- [ ] **`/merge` fails on a stacked pull request,** one based on another pull
      request. Seen in the run of 2026-12-14. It should explain why in a
      comment.
- [ ] **Intel Macs lose `macos-15-intel` in August 2027.** Move five workflows
      to `macos-26-intel` before then.
- [ ] **Delete old downloads and branches.** Needs the owner's yes, as it
      cannot be undone. Nine toolchain pre-releases are no longer named in the
      lock files, and about 30 remote branches are not merged into `main`.
      Check each one first.

## 4. Speed

Measure before and after each one.

- [ ] **Check function bodies in parallel.** From the last `TODO.md`. Confirm
      it fits the current design first.
- [ ] **Reuse work between command line runs.** No results are
      saved to disk today. The old idea is `docs/overall-design.md`, section 5, in
      git at `f17a7c17`.
- [ ] **Division of very wide constants is slow**
      (`crates/base/bigint/src/lib.rs:445`). Only if a real program needs it.

## 5. Code cleanup

- [-] Review the [type dependency cleanup plan](architecture-report.localplan.md#type-dependency-cleanup)
      one change at a time. The fresh reload panic is listed under compiler bugs.
  - [x] [Refresh the dependency map and review changed fields](architecture-report.localplan.md#dependency-audit-at-a62eded3) through `a62eded3`. [Changed links](build/rv/type-map-a62eded3/changes.svg).
  - [x] [Review pattern ownership](architecture-report.localplan.md#pattern-ownership).
    - [x] Fix `...` hover for mismatched structs, arrays and tuples. Committed locally in `507071a0`.
    - [x] Share `let` and `match` name recovery while preserving each binding rule. Committed locally in `4b67ae68`.
  - [x] [Check current declarations for by-value uses](architecture-report.localplan.md#by-value-declarations). Committed locally in `cd43d260`.
  - [x] [Isolate layouts per compile](architecture-report.localplan.md#layout-isolation). Both crashes fixed. Field resize used 56.6% fewer instructions against `cd43d260`. Pushed in `2e9ccb70`.
    - [x] [Reuse a whole unchanged check](architecture-report.localplan.md#unchanged-saves). Unchanged saves used 77.9–88.7% fewer instructions than the first prototype.
    - [x] [Preserve cycle errors across edits](architecture-report.localplan.md#constant-cycles-and-declaration-order). Verified both orders with the bundled language server in `878ae602`.
  - [ ] Review [three independent findings](architecture-report.localplan.md#dependency-audit-at-a62eded3) separately. Rename rebuilds a source map, LLVM replaces empty modules and implementation IDs expose local conversions.
  - [ ] [Design cause-and-effect diagnostics](architecture-report.localplan.md#cause-and-effect-in-diagnostics). Review warning policy separately.
  - [x] [Single-file editor queries](architecture-report.localplan.md#single-file-editor-queries). Coloring visits 6 facts instead of 523 in the 130-file check. References and rename stay project-wide. Committed locally in `af010067`.
  - [x] [Queue one LLVM batch](architecture-report.localplan.md#queue-one-llvm-batch). Six fields became three. Identical LLVM output. Committed locally in `e886657b`.
  - [x] [One declaration per interpreter frame](architecture-report.localplan.md#one-declaration-per-interpreter-frame). Frames shrank from 88 to 80 bytes. Committed locally in `9bc3b1e6`.
  - [x] [Reuse the validated callee](architecture-report.localplan.md#reuse-the-validated-callee). Indirect calls now look up the body once. Committed locally in `eb23f634`.
  - [x] [Use the declaration index in the driver](architecture-report.localplan.md#use-the-declaration-index-in-the-driver). One top-level lookup for `main`. Committed locally in `365d7633`.
  - [x] [Keep runtime symbols out of MIR](architecture-report.localplan.md#keep-runtime-symbols-out-of-mir). LLVM reads the runtime signatures directly. Committed locally in `c034b70d`.
  - [x] [Stop at the last type parameter](architecture-report.localplan.md#stop-at-the-last-type-parameter). Committed locally in `c0be7a19`.
  - [x] [Share positional pattern placement](architecture-report.localplan.md#share-positional-pattern-placement). Removed two temporary lists per array or tuple and the copy of tuple types. Committed locally in `c9831f3f`.
  - [x] [Skip mutable reservation work for shared-only borrows](architecture-report.localplan.md#shared-only-borrows). Zero reservation scans and three fewer allocations per measured shared-only body. Committed locally in `28631985`.
  - [x] [Share paths for move errors in one body](architecture-report.localplan.md#share-paths-for-move-errors-in-one-body). Six builds became one in the move fixture, with no copied instruction lists. Committed locally in `2a7c79c6`.
    - [x] [Correct the loop note for assignments](architecture-report.localplan.md#move-notes-and-execution-order). Keep the move error and labels. Show an earlier pass only when the move needs a jump back within the loop containing the use. Committed locally in `c02c2350`.
      - [x] [Compare loop information on incoming jumps](architecture-report.localplan.md#loop-information-on-incoming-jumps). Keep the private graph. Both alternatives used more memory and more instructions on loop errors.
  - [x] [Compare open text before copying](architecture-report.localplan.md#compare-open-text-before-copying). Sixteen unchanged open files now need zero text copies. Committed locally in `e149f523`.
  - [x] [Share one source map per diagnostic report](architecture-report.localplan.md#one-source-map-per-diagnostic-report). Empty checks build no file list. Other reports reuse one. Committed locally in `63af8011`.
    - [x] [Measure borrowing unchanged diagnostics](architecture-report.localplan.md#borrowing-diagnostics). Kept the trial separate. Fewer copies, higher peak CLI heap on existing fixtures.
  - [x] [Review error recovery after pattern placement](architecture-report.localplan.md#pattern-recovery). A later invalid field can hide an earlier typed binding.
    - [x] [Keep field bindings in source order](architecture-report.localplan.md#pattern-recovery) for `let` and `match`. Verified diagnostics and editor navigation in both orders. Committed locally in `799a2525`. [Mutable destructuring](architecture-report.localplan.md#mutable-destructuring) followed in `5299ccda`.
  - [x] [Measure before sharing interned lists](architecture-report.localplan.md#sharing-interned-lists). Compact IDs saved memory but added work on repeated lookups and edits.
    - [x] Use compact IDs for argument lists and interface methods. Committed locally in `a62eded3`.
  - [ ] [Separate field types from offsets after layout validity](architecture-report.localplan.md#changes-with-prerequisites).

- [ ] **Give visibility one owner.** `is_exported` reads only the name's first
      letter. It should ask the declaration, so the rule can change in one
      place. Include the alias leak in section 1 in the [visibility review](architecture-report.localplan.md#independent-language-decisions).
- [ ] **Remove `Results::reused`** when tests can observe skipped work directly
      ([steps 2 and 18](architecture-report.localplan.md#checker-and-reuse)).
- [ ] **Remove comments that repeat the code,** in the whole repository.
- [ ] **Simplify `write_real_text`** in `crates/model/src/semantic_types.rs`.
- [ ] **Recheck one diagnostic shortcut** (`crates/flow/src/loans/errors.rs:185`).
      It hides a label because of a drawing bug. The printer has changed since,
      so the label may work now.

## 6. Issues

- [ ] **Shorten #95.** Wildcards and nested patterns work. Only `A | B` and
      `if` conditions in a `match` are left.
- [ ] **Rewrite #64, #74, #82 and #134 when their turn comes.** They describe
      the old Go compiler or old syntax.

## 7. Packages

- [ ] **Dependencies between projects:** `[dependencies]` in `peeper.toml`, a
      lock file and version selection. Not started. The design waits for
      the owner's answers.

## 8. Playground and website

- [ ] **Rebuild the website's compiler.** Its copy is from 2026-12-13, so it
      misses the later fixes.
- [ ] **Input for running programs.** `read` is always empty in the browser.
      Waits for strings.
- [ ] **Show `run -interpret` output as it is written.** Today it appears only
      when the program ends (`crates/driver/peeper/src/driver.rs:216`).
- [ ] **A direct Peeper-to-WASM backend.** Maybe later; do not start unasked.

## Suggested order

1. Use the [five compiler priorities](architecture-report.localplan.md#work-order).
   Dependency audit, pattern review and [by-value checks](architecture-report.localplan.md#by-value-declarations) complete.
   [Layout isolation](architecture-report.localplan.md#layout-isolation) and [unchanged saves](architecture-report.localplan.md#unchanged-saves) pushed in `2e9ccb70`. Review [the constant, cycle and caller fixes](architecture-report.localplan.md#callers-before-the-callee) before committing.
   Diagnostics and earlier architecture work follow. Diagnostic design can proceed independently.
   [Review the parameter design](architecture-report.localplan.md#parameter-decisions-before-scheduling).
   Review source restrictions separately. Settle nesting before changing
   driver scheduling (21).
   After review of 22c, finish 22d → 22e → 22b before
   moving incremental state. Then separate editor facts, positions,
   direct reads and reuse, in that order.
2. Recheck remaining renames. Changes that need editor facts follow step 26.
3. The newest LLVM, then a new release.
