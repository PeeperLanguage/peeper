# Design page: editor facts kept, and references

Status: **approved 2026-12-08; 3.3 revised the same day: a hover is cheap
(4.4 ms), so the requests at the cursor keep their own check.**

Start with [what was built](#10-what-was-built) for the implementation.
The earlier sections describe the original problem and design options.

## 1. The problem

Each editor request checks again what the last compile already checked,
and throws away what it found, so nothing can answer a question about the
whole program.

- **A fresh checker per request.** `editor::hover`, `definition` and
  `completion` (`editor/src/lib.rs:43`, `:70`, `:128`) each call
  `Found::check` (`:198`), which makes a new type table, a new session and
  a new checker, checks the declaration at the cursor, and what it asks
  for on the way, and keeps its facts for that one answer.
- **Facts name the request's own table.** A fact holds `TypeId`s
  (`FactKind::Literal`, `PathType`, `Copy`, `Parameter`,
  `model/src/editor_facts.rs`) of the table `Found::check` made, and a
  local's (`Symbol::Local`) points into the THIR body it checked.
- **No question about the whole program.** Finding every use of a name,
  renaming it, or coloring each name by what it stands for needs the facts
  of every declaration; there is none to read, so there is no find
  references, rename, document highlight or semantic highlighting.

## 2. What stays true

- Every hover, definition and completion answer in the fixtures
  (`^ hover`, `^ definition`, `^ completion`) and the language server's
  tests.
- The CLI records neither facts nor reads. The language server requests
  both. A fresh editor check can collect facts without recording reads.

## 3. The design

### 3.1 Facts are kept with their results

`Results::with_editor` enables facts independently of `Results::reusable`.
Each module keeps facts by the signature or body that recorded them.
Retries replace that result's facts. [Reusing a result](reuse-per-declaration.md)
moves its facts with their declaration. Facts refer to `TypeId`s in the type
table kept by the session. Enabling capture after a compile without facts
requires a fresh check, even on an unchanged save.

### 3.2 No table of locals

Each local's declaration and uses name its slot in one checked body.
A `where` clause and the function body can use the same slot for unrelated
locals. Value parameters (`BoundParameter`) share an identity across both.
The signature keeps the parameter type even if its name fails to bind.
The body publishes the names it accepted for references and rename, so a
reused signature cannot preserve a binding that a later edit invalidates.
For a type parameter, the generic's own check records the same `TypeId`
at the declaration and each use. It identifies the declaration and the
parameter's position, not its spelling or the type given by a caller.
References use those facts directly. Hover, definition and completion
select the checked body at the cursor, including a constraint or a
module constant's initializer (3.3). Only a cursor query keeps that
initializer or constraint body. Reusable checks drop it immediately.

When a constraint fails, callers still see an invalid function type.
The checker keeps the real type for the function's own body, even when
it reuses the declaration. This keeps parameter bindings available in
the signature, constraints and body. The CLI reports errors in the body
too. The body is never lowered.

### 3.3 What reads the kept facts

**Hover, definition and completion keep their own check** of the
declaration at the cursor (`Found::check`). It is cheap: a hover inside the
last function of a benchmark-sized program (10 modules of 2,000 functions)
takes 4.4 ms in a release build. It reads the program as loaded for the
request, newer than the last compile, which runs once typing pauses
(`DEBOUNCE`); and completion needs the checked body at the cursor (the
expression before a `.`, the locals in scope) and the checker's names.

**References, document highlight, rename and semantic tokens read the kept
facts:** they need every declaration's, which a check of one does not
give, and a check of all would be a compile per request. The browser
also runs the [language server](../crates/driver/browser/src/lib.rs)
and uses its saved results.

### 3.4 References, without a stored index

The uses of a declaration, a member, a type parameter or a local are the
kept facts that name it, plus its declared name. They are found by
scanning the program's kept facts. [References and rename](../crates/driver/editor/src/lib.rs)
share this scan. Rename keeps the enclosing declaration of each use for
collision checks, so it can skip a second scan of the facts.

- **Find references:** every use, in every module.
- **Document highlight:** the uses in the file asked about.
- **Rename:** every use and the declaration, as one workspace edit. The
  new name must be one identifier (the lexer decides) and not already
  used in a declaration the rename reaches or taken in its scope. Type
  parameters and module-level types, functions and constants cannot be
  renamed to a built-in type, a module declaration or an import name.
  Rename and the module loader use the same lookup: a function
  declared on a type cannot take the name of a struct field, interface
  method or enum case on that type, and vice versa. If another module
  uses a declaration or enum case, rename must preserve whether it is
  exported (the case of its first letter). Rename never edits a different
  package, such as a bundled library. A lone file belongs to the project.
  The package, not a folder, decides, so the playground keeps the same rule.
  A method required by an interface cannot be renamed, even from a call.
  The kept facts link the call to the requirement, not to its implementations.
  Renaming just those two could silently call a different function. A function
  declared separately on the interface is still an ordinary declaration.
- **Semantic tokens:** each name fact and each declaration's own name, by
  what it stands for (`editor::name_classes`): a module, a type (struct,
  interface, enum, distinct type, alias or built-in), a type parameter, a function or
  method, a field, a parameter, a variable or a constant. The checker
  marks parameter bindings and their uses. Null while the file has
  a change no compile has seen; the server asks the editor to ask again
  after each compile (`workspace/semanticTokens/refresh`).

## 4. What this deletes

Nothing: it adds the whole-program features. The requests at the cursor
keep their check (3.3).

## 5. Hard cases

- **A request before the compile after an edit.** The kept facts are of
  the text the last compile saw; the language server compiles after each
  change (`DEBOUNCE`), and answers from the last compile until then, as
  it publishes its diagnostics. Completion, on the text as typed, keeps
  its own check.
- **A name used through an import alias, and a method through a type.**
  The fact names the declaration, so the use counts wherever it is
  written; rename edits the name, never the alias.
- **A generic's copy.** Copies record no facts (`Checker::record`); the
  generic's own check, its body's too (`check_body`, which every caller
  now records through), records its text's, once.
- **A name with no declaration** (a built-in type) has no references and
  cannot be renamed.

## 6. Measures

| | Before | Target |
| --- | --- | --- |
| Time of a hover on the benchmark program | 4.4 ms | unchanged |
| Memory of the kept facts, benchmark program, language server | measured first | stated |
| Find references, rename, document highlight, semantic tokens | none | each, with fixture marks |

## 7. How it is checked

- Every fixture's `^` questions answered as now.
- New marks: `^ references` (each use, by line), `^ highlight`,
  `^ rename <name>` (the edited lines, or why it is refused), and
  `^ tokens` (the semantic tokens of the line above).
- The language server's run over every fixture.

## 8. Order

1. **Facts kept with their results;** references and document highlight
   read them.
2. **Rename.**
3. **Semantic tokens.**

Each part keeps every test passing and stops for review.

## 9. Decided

1. Completion keeps a check of its own (3.3), on the text as typed; the
   other requests read kept facts.
2. Rename must preserve what each use means or refuse the whole edit (3.4).
   Renaming interface requirements needs the checker's links to the
   implementing functions first.

## 10. What was built

### Part 1 (facts kept; references and document highlight)

- `Checker::record` reads the owning result from the active frame.
  Only a declaration's own check records facts for its source text.
  The program index keeps names for references, rename and semantic tokens.
  `Checker::record` and `Found::name_holding` use `FactKind::is_name` to tell
  names from literal types, path types, tuple positions, member owners and
  pattern types. Only cursor queries keep these details. For a generic call,
  `record_copy` also enriches the name with the signature and aliases seen
  by the caller.
  Reuse moves accepted facts into the new index. Finishing a module
  releases rejected facts.
- `editor::references` finds what the name at the cursor stands for (a
  declaration, a member, or a local of one checked body) and every kept fact
  naming it, a declaration's own name too; the language server answers
  `textDocument/references` and `textDocument/documentHighlight` from it.
- Fixture marks `^ references` and `^ highlight`
  (`editor/names_across_modules`); `references_follow_a_reused_declaration`
  checks that after an edit above a function, a reusing compile's
  references are where a fresh compile's are.

Measured on the benchmark program (10 modules of 2,000 functions; a
release build of the compile, wall time, median of three, and peak
memory):

| Compile | Time | Memory |
| --- | --- | --- |
| As the command line compiles: nothing kept | 528 ms | 190 MB |
| As the language server compiles, facts off: reads kept | 606 ms | 221 MB |
| As the language server compiles: reads and 440,007 facts kept | 688 ms | 238 MB |

Facts cost the language server's full compile 82 ms and 17 MB (about 40
bytes a fact); a compile after an edit reuses most results and records
facts only for what it checks again.

### Part 2 (rename)

- `editor::rename` checks the new name with the lexer, finds the places
  `references` gives (the two share `named_at` and `places_of`), and
  refuses by the four rules of 3.4; the language server turns the places
  into one workspace edit (`convert::workspace_edit`, as code actions do)
  or answers the refusal as a failed request.
- Fixture mark `^ rename <new name>` (`editor/rename`): a local, a
  function across modules and a field renamed; each refusal once.

### Part 3 (semantic tokens)

- `editor::name_classes` classes each name of a file, protocol-free; the
  language server encodes them (`convert::semantic_tokens`, a constant a
  `variable` with `readonly`) and refreshes the editor's after each
  compile when it can.
- Fixed on the way: a generic's own body check recorded no facts
  (`compile` passed `false`), so references, rename and tokens missed
  names in generic bodies; `check_body` lost its `records_facts`
  parameter, since its check is always the body's one. And a rename
  right after an edit used the old text's places: it is now refused until
  the compile has seen each file it edits (`is_editor_text`, the rule
  `modules_of` keeps).
- Fixture marks `^ tokens` (`editor/name_colors`), and
  `kept_fact_answers_wait_for_the_compile`.

### The playground

The browser checker (`crates/driver/browser`) answers `place.ask` of
`references` and `rename` (with `new_name`), and `tokens` of a file, each
from a compile that keeps its facts, as the language server reads them;
the website's playground editor asks for references, highlight and
rename. A request there takes about 9 ms in the wasm build on the home
page's example. Its colors from tokens wait for a choice of colors.

