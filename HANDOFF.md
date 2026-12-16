# Resume compiler work

Give the next agent access to the working tree. Fill in the plan name,
action and stopping point in this prompt.

> Read HANDOFF.md and `<task>.localplan.md`. Check the plan against the
> working tree. Explain the design and any failing checks. Then do
> `<approved action>` and stop at `<review boundary>`.

On another machine, bring the matching base commit, staged and unstaged
changes, new source and test files, and the ignored task plan. A fresh clone
alone loses the unfinished work.

## Start from the working tree

1. Read [CHECKLIST.md](./CHECKLIST.md), [AGENTS.md](./AGENTS.md),
   [RULES.md](./RULES.md), [rust-style.md](./rust-style.md) and the named
   plan. If no plan was named, match the request to the `TASK` and `STATUS`
   of root `*.localplan.md` files. Several plans can share a branch.
2. Compare the plan with the working tree before editing.

   ```sh
   git rev-parse HEAD
   git status --short --branch --untracked-files=all
   git diff --cached
   git diff
   ```

   Read relevant untracked files separately. Neither diff shows them.
   If the plan lists a new file that is missing, check whether the transfer
   was incomplete before rewriting its callers. Preserve unrelated work,
   including other edits in the same file.
3. Trace the example in the plan from the function that makes the decision
   to its consumers. Check the claimed invariant and reproduce the current
   failure when possible. If the plan is stale, recover what changed from
   source and tests. Leave ambiguous edits alone and ask if scope is unclear.
   For an expected failure midway through a change, check which side of
   the change is unfinished before touching a diagnostic or test.
4. State the intended behavior, what is unfinished and the next authorized
   action. Follow the owner's latest instruction. A pending step in a plan
   grants no permission to edit, commit or publish.

## Review the design before calling it done

Ask which decisions would need to change for one similar feature. Point to
the code that owns each decision and explain what the next feature could
reuse. For example, could a vector describe its elements once and reuse
the walks that already handle arrays, tuples and structs? Could a method
resolve its receiver and reuse ordinary function argument checks?

Use these questions to find repeated rules. Keep genuinely different
semantics explicit. Avoid adding hooks for hypothetical features. Passing
tests still leave ownership, complexity and compile cost to review.

## Task plan

Copy this block into `<task>.localplan.md` for a new task. Keep the first
screen useful during a failure. Link to long evidence where it lives.

```text
TASK: <goal and a small Peeper example or other reproducer>
STATUS: active|blocked|done
STEP: <what is happening now, including any partial edit>
NEXT: <one precise action at file and symbol, or decision needed from owner>
NOTES:
Status: [ ] not started, [-] in progress, [x] done.

- [x] <completed step, with its commit>
- [-] <step in progress>
  - [x] <a part of it, done>
  - [ ] <a part of it, not started>
- [ ] <pending or blocked step>

DONE:
- <completed work, branch, base, commits if any, validation and results>
- <decision, owner in source, reason, alternatives ruled out and evidence>
- <what a similar feature would reuse, remaining repeated decisions and cost>

CURRENT STATE:
- <branch and HEAD, approved scope, exclusions and review boundary>
- <staged, unstaged and untracked work by purpose, mixed or unrelated edits>
- <last working point, what changed since, unfinished producer and consumers>
- <intended end state, approved decisions and proposals still awaiting review>
- <failure and exact repro, expected vs observed, pre-existing or new,
   intentional intermediate state, unexpected regression or environment block>

STEP N: <repeat for each remaining step>
- <goal, why, files and symbols, approach and invariants to preserve>
- <check and expected result, exact point to stop for review>

KNOWN RISKS:
- <what must stay true, where it can break, open questions, temporary work
   to remove and when>

RESUME CHECKLIST:
- <first files and symbols to inspect, relevant design notes and fixtures>
- <latest commands and outcomes, what changed since, skipped checks and why>
- <next edit or decision, how to prove it works, remaining design review>
```

Keep `NOTES` one nested checklist in working order, with no numbers or ids.
A part of a step, or an issue found while doing it, is its child, indented
two spaces more. Each line starts with `[ ]`, `[-]` or `[x]`. Put an issue
found by a review or a measurement on the list at once, fixed or not; one
outside every step goes under a "Found while working" parent.
