# Design page: the compiler's layout

Decided by Fuad on 2026-11-18, after the registry pilot (kept as a stash).
Each phase has its own vocabulary. Rust checks exhaustive matches when a
new kind is added. For combinations of existing kinds, reuse the operation
that already checks them and test both successful and failed uses.

## The rules

1. **One list per phase.** Each phase names every kind it knows once, as
   a closed Rust `enum`: tokens (`token`), syntax nodes (`syntax/tree`
   `ast.rs`), checked types (`model` `semantic_types.rs`), THIR nodes
   (`model`) and MIR nodes (`mir`). The list holds names and shapes, no logic.
2. **One exhaustive dispatch per operation.** For a question that applies
   to every kind, use one `match` with no `_ =>` arm, so a new kind is a compile
   error at the exact place its handler goes. A dispatch function carries
   `#[deny(clippy::wildcard_enum_match_arm,
   clippy::match_wildcard_for_single_variants)]`, so a `_ =>` added to it
   later fails clippy. A concept file must be named by a `mod` line;
   `cargo dev lint` fails on a source file no `mod` names, which Rust
   would skip without a word.
3. **Keep each decision with its owner.** A feature calls the checks it
   needs. An array literal and a variadic call both ask the spread checker
   about their entries. Neither needs its own list of spreadable types.
   Keep the feature's parsing and checking in the respective phases.
4. **Each fact about a type has one exhaustive function.** A question
   every checked type must answer (how it is laid out and held, whether
   it copies or holds loans, its text and hash) is one `match` in
   `semantic_types` or `layout.rs`, with the lints of rule 2, so a new
   type is a compile error at each. An answer is worked out when asked,
   not stored: each is one `match`. One is stored: whether a type is open
   (`docs/generics.md`), asked of every type checked, is worked out once
   when the type is interned, by the same kind of `match`. The other phases read the answers and
   do not decide them again. A `match` that asks only "is it an array?"
   keeps its `_ =>`: a new type is not an array.
5. **Conversions are decided in one file**, `semantic_types/conversions.rs`,
   by the pair of types: whether a value converts, with `as` or without,
   and the cast that does it. A pair it does not name is refused. Lowering
   and the constant folder take the cast from it and decide nothing again.
   An integer cast (`bool` is `Integer::BOOL`) is `Integer::cast_to`, which
   this file calls and lowering calls for a range's walk too: one rule,
   two callers.
6. **THIR and MIR hold core ideas only.** A concept checks into core THIR
   nodes, so lowering needs no handler for it unless it brings a new core
   idea. MIR already follows this; LLVM, borrow flow and the interpreter
   read only MIR.
7. **No runtime registry.** No table found by address, no `Any`, no type
   parameter for the language: plain enums and functions.

## Layout

```
syntax/token        the list of tokens
syntax/lexer        engine
syntax/tree         the `tree` crate. ast.rs: the list of nodes;
                    operators.rs: the precedence ladder
syntax/parser       lib.rs engine; RULES (token → parse function, built once);
                    expression.rs, statement.rs, declaration.rs, types.rs:
                    the rules; concepts/: one file per concept (arrays.rs,
                    pipes.rs, ...)
resolve             uses the loaded tables for module and type names,
                    visibility and prelude fallback. The caller chooses
                    whether to record each lookup.
check               lib.rs defines Checker, Tables and the services supplied
                    by the driver. core/ checks declarations, statements and
                    expressions. Its concepts/ holds individual features.
                    core/builder.rs owns local scope. core/statement/locals.rs
                    checks let statements. core/constants.rs checks compile-time
                    expressions. fold/ evaluates known operands.
                    observe.rs delivers semantic facts to an optional consumer.
                    observe/recovery.rs recovers receivers for completion.
                    dependencies.rs describes the inputs a check used.
driver/compile      schedules checks, lowering and flow and delivers output.
                    incremental/ records reads, compares snapshots and
                    restores groups of results after edits.
driver/index        source_index stores program names across checks.
driver/editor       query.rs collects facts for one cursor, including
                    rejected members of imported types. The editor answers
                    queries for the language server.
driver/lsp          owns document updates, freshness and protocol messages.
driver/browser      runs the same server in a WebAssembly instance.
model               loaded program and names, THIR, semantic types, layout,
                    and arithmetic. semantic_types.rs defines
                    the type table. Its submodules handle individual types
                    and conversions.
mir                 MIR bodies, instructions and constant values
base/machine        target machines and calling conventions
lower               engine and dispatch over core THIR nodes
flow, eval          MIR only
backend/llvm        MIR only
base, driver, tools shared pieces, the programs that run the phases, tools
```

## Which work does a compile request?

[Compile](../crates/driver/compile/src/lib.rs) can check a program on its
own. Build it with `cargo build -p compile`. Its normal dependencies exclude
`source_index`, `editor`, `lsp` and `llvm`. The bundled `peeper` includes the
language server, which enables `compile/incremental`. This Cargo feature
makes reuse available. Only `Results::reusable()` requests it for a run.

Choose `source_index::Index` once, when attaching an observer to plain
results. Pass the returned results to the next run. Read the index through
`results.observer()`. A plain compile stores `()` instead.

| Initial results | Keep edit dependencies | Keep names for editor queries |
| --- | --- | --- |
| `Results::default()` | No | No |
| `Results::reusable()` | Yes | No |
| `Results::default().observe::<Index>()` | No | Yes |
| `Results::reusable().observe::<Index>()` | Yes | Yes |

The [checker](../crates/check/src/core/scope.rs) handles local bindings, type
parameters and builtins. It asks [resolve](../crates/resolve/src/lib.rs)
about module and type names. The [incremental compiler](../crates/driver/compile/src/incremental/tracking.rs)
can record each answer, including misses. The [index](../crates/driver/index/src/lib.rs)
can record the final meaning at its source location. Both use the original
check. Restoring an import or validating an old lookup uses `resolve::untracked`.

[`Type::fields`](../crates/model/src/semantic_types.rs) classifies every
type. Adding a type requires choosing its field behavior. Checking and
completion use [`resolve::fields`](../crates/resolve/src/lib.rs) to supply
the declaration kind when a generic struct is still open.

Method lookup runs independently of fields. For `type D &I`, `D` keeps its
own functions and can inherit methods from `I`. An exact call looks up
one name. Completion and typo suggestions share `Resolver::methods`.
A private or static function still hides the interface method of that
name. Only functions taking `self` are offered after a dot.

[`resolve_field`](../crates/check/src/core/scope.rs) reads the declaration
even if the field is missing. On success it identifies the member for
the editor and selects its type through
[`member_type`](../crates/check/src/core/results.rs). Struct literals and patterns
use `listed_field` to supply the receiver type before that same lookup.
These callers need no separate editor or incremental implementation.

[`Tables`](../crates/check/src/lib.rs) keeps readers of unfinished constants
because a failed borrow check can invalidate them in any mode. Only a
reusable [session](../crates/driver/compile/src/session.rs) keeps
[`Tracking`](../crates/driver/compile/src/incremental.rs) to decide what an edit
invalidates. A nested check sees the same session.

At module completion the [snapshot](../crates/driver/compile/src/incremental/snapshot.rs)
keeps the inputs of finished checks. After an edit, [reuse](../crates/driver/compile/src/incremental/reuse.rs)
compares their [fingerprints](../crates/driver/compile/src/incremental/fingerprint.rs)
before restoring a group. The [checker](../crates/check/src/dependencies.rs)
contributes the checked value, members and layout. A change to a field can
invalidate a reader even when the type ID stays the same.

An ordinary compile has no [sink](../crates/check/src/observe.rs).
The [program index](../crates/driver/index/src/lib.rs) keeps names and
restores their positions after edits through `ProgramLifecycle`.
A [cursor query](../crates/driver/editor/src/query.rs) instead supplies
temporary storage for [recovery](../crates/check/src/observe/recovery.rs).
For example, if a field of `Point` is invalid, the checker can still use
`p: Point` to suggest valid members at `p.`. The checked type stays invalid.

The [editor](../crates/driver/editor/src/lib.rs) uses the saved names for
references. Local rename asks `resolve` about the proposed spelling.
[Completion](../crates/driver/editor/src/completion/names.rs) combines locals,
type parameters and builtins with visible names from `resolve`. These queries
do not add dependencies to a compilation. Hover checks the declaration at the
cursor against the current text. The [server](../crates/driver/lsp/src/server/requests.rs)
decides whether saved answers are fresh enough. See [output and reuse](ir-design.md#function-output)
for the independent choice of MIR or THIR output.

## Adding a feature

| Step | Where | Found by |
| --- | --- | --- |
| a token, if new | `token` | the developer |
| a precedence rung, if new | `tree/operators.rs` | the developer |
| the node | `tree/ast.rs` | the developer: the start |
| how it is read | `parser/src/concepts/<concept>.rs`, a rule in the parser | the developer |
| its precedence, dump, check | the exhaustive `match`es | compile errors |
| how it is checked | `check/src/core/concepts/<concept>.rs` | the dispatch arm calls it |
| a new type | `semantic_types.rs`, then each fact it must answer | compile errors |

### Where to add a rule

Follow the operation that owns the decision. A feature can reuse several
operations. When a rule does not apply, say so in its existing result.
For example, [`BinaryOp::short_circuit_value`](../crates/syntax/tree/src/operators.rs)
returns `Some(false)` for `&&` and `None` for `+`. A new operator must answer
the same question. Both checking and lowering use the answer.

| Decision | Entry point |
| --- | --- |
| Can this block expression end a statement or match arm? | [`Rules::block_expression`](../crates/syntax/parser/src/statement.rs) registers the parse function and boundary rule together. |
| Does this name hide another local? | [`ThirBuilder::bind`](../crates/check/src/core/builder.rs) installs the binding and saves the previous one for scope exit. |
| What type does this expression need? | [`check_with_target`](../crates/check/src/core/expression.rs) passes the available context to the expression. A missing argument can leave the target undecided. |
| How many values does `xs...` contribute? | Arrays and variadic calls use [`check_entries`](../crates/check/src/core/expression/entries.rs). It asks [`check_spread`](../crates/check/src/core/concepts/spreads.rs) once per spread. |
| Where does an expression write its result? | [`lower_expr`](../crates/lower/src/expression.rs) dispatches on the checked expression and passes on the destination when available. |
| What does a MIR instruction touch? | [`InstructionKind`](../crates/mir/src/lib.rs) reports places through `accesses` and direct inputs through `operands`. `PlaceRef::operands` gives any base address and indexes. Flow decides loan conflicts. |

### How checks fit together

For `a[i] = x`, find the owner of each decision before adding code.

1. [Array indexing](../crates/check/src/core/concepts/arrays.rs) asks the type for
   its element and length, then requires an integer index. Generated loop
   accesses use this same function. [THIR](../crates/model/src/thir.rs)
   checks a known position against the length. A failed index keeps its
   element type so `a[9] = true` can still report a wrong value type.
2. [Assignment](../crates/check/src/core/statement/assignments.rs) asks
   [access checking](../crates/check/src/core/expression/borrows.rs) whether the
   destination can be written. It checks `x` against the destination type
   or applies the ordinary operator rules for `+=`. The
   [parser](../crates/syntax/parser/src/expression.rs) registers `+` and
   `+=` together.
3. `Body::assign` needs a writable target and valid operands to build a
   write. On failure, the checker preserves the effects of evaluating `x`
   and then locating `a[i]`. Flow can still check moves and loans.

Rust prevents other crates from constructing these two THIR variants
directly. It cannot verify that a caller chose the right type or granted
permission correctly. [Mix valid and invalid writes](../test_programs/arrays/negative_indexed_write.peep)
and [check which writes survived](../crates/check/src/core/testing/tests.rs).

## Measures

Each step reports these before and after:

- places to touch to add a node, and how many of them a compile error finds;
- facts every type must answer that still have a `_ =>`, and decisions
  about types written in two places;
- crates that name a concept's node or type.

## Steps

1. Dissolve `features`: concept files in `parser` and `semantic`, one
   `parser::RULES`, no `CheckHooks`; the tree's `Feature*` wrappers are
   folded into the lists, so the main `match` of each phase is the
   dispatch. Done. Measured by adding a probe `Expr` variant: the
   compiler then points at precedence, dump and the check dispatch (3
   compile errors, 2 before); a node is named in 3 crates (tree, parser,
   semantic), 4 before.
2. Type facts. Done. `borrows`, `holds_loans` and `holders_in` lost
   their `_ =>`; `layout::held` (register, two words, memory, nothing; since
   replaced by `layout::Representation`, kept beside each type)
   replaces lowering's `class` list and `layout::in_memory`; lowering's
   list of types lent again on a move reads `borrows`. A probe `Type`
   variant now stops the build at 8 facts (4 before); facts with a
   `_ =>` 4 → 0; decisions written twice 2 → 0.
3. Conversions in one file. Done. `Conversion::Implicit` and
   `Conversion::NeedsCast` carry the cast (`mir::Cast`, renamed from
   `mir::Conversion`, so one file does not use two types named
   `Conversion`); `lower::arithmetic::cast_conversion`, a second match over
   the same pairs whose `_ =>` relied on the checker agreeing, is gone, and
   the checker's two hand-made `Conversion::Implicit` ask
   `Types::conversion`. Places that decide how a pair converts 2 → 1;
   conversions made by hand 2 → 0.
4. THIR nodes named after a concept become core ideas, where one exists.
   Done, with no change: none has one. `Range` and `ForRange` walk with
   wrapping arithmetic, which THIR has no node for; `ToInterface` needs a
   function's address, which THIR cannot name; `StructLiteral` and
   `ArrayLiteral` differ in spreads; `Length`, `Slice`, `Address`, `Panic`
   and `Temporary` are core already.
5. The phases at the top of `crates/`: `kernel/` is gone, a folder is named
   as its package (`check/`, was `kernel/semantic`), and the tree crate is
   `tree` (was `syntax`), so `syntax/` names the group.
6. The lint of rule 2 on the last dispatches: `check_statement`,
   `resolve_type` and the dump's `item`. Their inner two-arm "is it X?"
   matches became `if let`, and `self`'s owner lists its impossible cases.
   A probe `Stmt` variant stops the build at the dump and the check.
   The same lint is on lowering's `lower_expr` and `lower_statement`, and
   on every match over all of MIR's instructions: the interpreter's
   `run_instruction`, LLVM's `write_instruction`, and `mir.rs`'s
   `accesses`, `operands`, `class_of` and its text writer. Their two "is
   it X?" matches became `if let`.
7. Review fixes. The parser's `decl.rs`, `expr.rs` and `stmt.rs` are
   `declaration.rs`, `expression.rs` and `statement.rs`, and its
   `literals.rs` is `expression/literals.rs`, as in the checker. A `bool`
   converts as `Integer::BOOL` in the conversions file and in lowering, so
   its cast is written once. The files that name `layout::Representation`
   import its module (`use model::layout;`), two levels deep, as every other
   `use`; `mir::Cast` needs no `use`, `mir` being a crate of its own.
