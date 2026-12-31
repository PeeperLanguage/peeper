# Compiler Engineering Guidelines

This document offers optional compiler-specific design-review heuristics. Mandatory requirements live in `RULES.md`. These heuristics do not define language syntax, semantics, package layout, phase order, or required representations.

Guidance is split by concern:

- [RULES.md](RULES.md) defines mandatory, durable engineering requirements.
- [AGENTS.md](AGENTS.md) defines agent workflow and review gates.
- The focused design documents in [docs](docs) record approved language intent.
- Architecture maps record current source structure.

None of these documents proves technical correctness through precedence. Verify claims against explicit requirements, source, tests, and engineering purpose.

When this document conflicts with verified compiler correctness or an approved
design, do not follow it silently. Report conflict and evidence so maintainer can
decide whether guideline or design must change.

Current compiler structure is described in
[docs/architecture.md](docs/architecture.md), and checking, THIR, MIR and LLVM in
[docs/ir-design.md](docs/ir-design.md). Verify both against source.

## 1. Priorities

Use this order when trade-offs are real:

1. correctness
2. clear semantics and invariants
3. maintainability
4. diagnostic quality
5. performance

Do not copy architecture from another compiler without a Peeper-specific need.
Small scope is acceptable. Fake boundaries, placeholder artifacts, and designs
known to require replacement are not.

## 2. Establish Ownership Before Implementation

When one owner would prevent divergent decisions, identify:

- input artifact;
- output artifact or observable effect;
- invariants established;
- diagnostics emitted;
- consumers;
- invalidation and lifetime rules.

A package, phase, result, or helper is justified by owned behavior, not by a
possible future use. Do not create generic `common`, `results`, `flow`, or
`analysis` containers without multiple concrete consumers and a stable shared
contract.

Package names should describe current responsibility. Exact directory layout may
change as ownership becomes clearer; this document does not freeze it.

### How Peeper features compose

[Simple Design](RULES.md#simple-design) guides how we choose a solution.
**Feature-oriented design** guides where each rule belongs. A feature owns
its syntax, checks and translation into simpler operations. The core walks
types, follows control flow and executes instructions. **Composition** means
that features work together through shared operations without a separate
rule for each pair.

**A pipe into a method.** In [`2 |> counter.scaled(1)`](test_programs/pipes/run_pipe_calls.peep#L31),
the [pipe checker](crates/check/src/core/concepts/pipes.rs#L51-L53) puts `2` first
in the written arguments. The [call checker](crates/check/src/core/functions/calls.rs#L144-L147)
resolves `counter` as the receiver and checks the arguments just as it
would for `counter.scaled(2, 1)`. The pipe has no rule for `self`.

**A slice in a constant.** When lowering a slice, the address can come from
[read-only data](crates/lower/src/expression.rs#L975) or a
[borrow](crates/lower/src/expression.rs#L1212). Both paths use
[`slice_words`](crates/lower/src/expression.rs#L1289) to store the address
and length. Across the [MIR boundary](docs/feature-free-mir.md#1-the-rule-this-page-serves),
the interpreter and LLVM backend handle ordinary stores.

**Try a future change on paper.** Suppose Peeper gained a vector type.
If it meets the requirements for an array element, an array of vectors
should work immediately. Try the reverse nesting wherever it is legal.
If the array code needs to ask “is this a vector?”, check what the new
type failed to describe or what the array code assumes about its elements.
Test the combination through the same operations as other element types.

## 3. Evaluate Representation Boundaries

A useful starting point is keeping facts near code that can establish them. Current examples are:

- lexer produces tokens;
- parser and AST preserve source syntax and locations;
- semantic analysis resolves names, types, and language rules;
- control-flow representation preserves topology and semantic edge meaning;
- lowering preserves established facts while changing representation;
- backend layout and code generation own physical representation.

Treat semantic conclusions stored in syntax nodes as coupling risk. Explicit semantic artifacts or side tables keyed by stable identity are often clearer, but compare them with direct alternatives.

Repeatedly rediscovering already established method selection, symbol identity, type decisions, or ownership facts is also coupling risk. Prefer reuse when one producer can publish trustworthy evidence without creating a heavier boundary.

Current compiler separates semantic identity from physical layout. Any redesign must preserve source-visible field meaning, symbol identity, diagnostics, and backend correctness even if mapping mechanism changes.

## 4. Derive Phase Order From Dependencies

Do not treat a phase list in documentation as proof of correct order. For each
analysis or transform, determine required inputs and guarantees from inspected
code and tests.

Useful dependency principles:

- name-dependent work requires resolved identities;
- type-dependent work requires necessary semantic types;
- path-sensitive work requires control-flow topology that preserves relevant
  source paths and edge meaning;
- lowering consumes semantic evidence instead of recreating it;
- optimization runs only after every mandatory analysis that needs preserved
  source structure.

An optimization must not remove source-reachable structure solely because a
condition is constant before mandatory semantic checks finish. Typed expression
folding and control-flow simplification are distinct operations with distinct
scheduling requirements.

If two analyses depend on each other, make cooperation explicit through a
well-defined query, staged artifact, or fixed-point contract. Do not invent an
arbitrary total order to hide dependency.

## 5. Make Control Flow Explicit

Control-flow-sensitive rules need evidence about reachability and predecessors. Current examples include return completeness, definite initialization, ownership state, and tagged-variant narrowing.

When analyses depend on true/false, return, unwind, or cleanup meaning, represent that meaning explicitly rather than relying on successor order.

Any representation must keep terminating paths from contributing facts to continuation joins and unreachable paths from corrupting reachable facts.

Current CFG separates topology from cleanup and narrowing outputs. Keep or replace that split based on which ownership makes invariants easiest to understand and validate.

Current tagged-variant narrowing flow is documented in architecture maps. When reviewing it, verify that downstream consumers use established evidence rather than independently re-detecting equivalent source facts. Shared representation is useful only while optional syntax and named enums retain their distinct semantics.

## 6. Centralize Structural Traversal

Ask what fact the caller needs before choosing how to get it.

1. **Can we skip the walk?** For example, [`Types::is_open`](crates/model/src/semantic_types.rs#L763)
   reads whether a type still depends on unresolved arguments. The compiler
   [already established that fact](crates/model/src/semantic_types.rs#L521)
   when it first recorded the type. Callers need no recursion.
2. **Can existing work supply the answer?** Check the current owner and its
   callers. Reuse a result while it is valid, or collect the fact during a
   walk that already visits the right nodes in the right order.
3. **If we must walk, who knows the children?** Define that once on the
   structure being walked. For example, [`Types::parts`](crates/model/src/semantic_types.rs#L1047)
   exposes an array's element type. A vector could expose its element there
   too. Operations that only visit the parts would pick it up automatically.

Apply the same test to syntax trees, checked expressions and MIR. A
`match` that decides a type's layout may need a new arm. A `match` that
only rediscovers its children duplicates structural knowledge. Keep
coverage exhaustive so a missing child fails compilation or a focused test.
Separate passes can be necessary when a later decision needs completed
results from an earlier one. Explain the dependency.

Do not introduce a generic dataflow framework from similar-looking worklists alone. Compare alternatives first. Shared solver is justified only when several analyses demonstrate stable common mechanics without hiding state, join, direction, edge, or diagnostic rules.

## 7. Preserve Behavior During Refactors

Before replacing or moving code, audit everything old path owns:

- diagnostics and spans;
- validation and invariant checks;
- mutation and cached state;
- normalization and fallback behavior;
- target or backend differences;
- incremental invalidation;
- debug or dump output relied on by tests.

Moving code is incomplete until old owner and stale access path are removed.
Do not preserve obsolete names through pass-through wrappers or aliases. Follow
replacement and helper rules in `RULES.md`.

## 8. Define Incremental Artifacts Honestly

Every reusable artifact needs explicit production, consumption, invalidation,
and reset rules. A scheduler state is not automatically a safe cache boundary.

Support only checkpoints compiler can reconstruct correctly. If one object mixes
facts from multiple stages, either split ownership or document which checkpoints
can safely retain it.

Fingerprint equality must imply equality of interface visible to dependent
compilation. Syntax fingerprints may support early conservative invalidation;
semantic fingerprints must use canonical semantic identity for exported API.
LSP is one consumer of incremental results, not architectural owner of compiler
invalidation.

Cache behavior must remain understandable through focused tests. Avoid caches
whose keys, retained facts, or invalidation propagation cannot be stated plainly.

## 9. Diagnostics And Failures

User errors produce diagnostics with concrete source spans and stable codes where
exposed. Prefer root-cause diagnostics over cascades.

Broken compiler invariants must fail clearly. Do not turn internal corruption or
an unhandled sealed node kind into a misleading user diagnostic or silent skip.

When moving a check between stages, preserve diagnostic text, source identity,
ordering where observable, and deduplication unless change is intentional and
tested.

## 10. Verification

Use `RULES.md` for mandatory commands and fixture requirements. Compiler changes
also need evidence proportional to boundary crossed:

- bug fixes begin with focused regression reproducing old failure;
- language behavior uses positive and applicable negative test programs in `test_programs/`;
- traversal changes test completeness and newly reachable child nodes;
- flow changes test branches, joins, loops, termination, and unreachable paths;
- incremental changes test unchanged reuse and dependent invalidation;
- lowering changes prove accepted semantics remain lowerable through affected
  backends;
- representation changes verify dumps, diagnostics, and source identity where
  relevant.

Passing unit tests do not prove phase ownership is correct. Review actual inputs,
outputs, consumers, and invalidation paths after change.

## 11. Decision Checklist

Before implementation:

1. What compiler concept changes?
2. Which existing owner already implements part of it?
3. What evidence does change require from earlier stages?
4. Which later stages consume its result?
5. Does change repeat traversal, lookup, formatting, or semantic discovery?
6. Can unsupported cases fail early and clearly?
7. What cache, diagnostic, source-map, or backend behavior can regress?
8. Which focused test proves boundary and failure mode?

If guideline suggests one design but inspected evidence supports another, record
conflict and present options. Maintainer decides policy; implementation must not
silently encode disputed assumption.
