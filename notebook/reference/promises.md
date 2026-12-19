# Promises and assumptions

**Status:** Decided

## The problem

A platform's operation says its name and its types, and nothing of what it does.
An agent writes its implementation. Buttermilk proves what the program asks of the
platform, and its tests record each call, but the implementation behind the call
was bound by nothing: a notification centre that adds a second notification where
it should replace the first matches its declaration exactly.

## Promises and assumptions

An operation states what it does after its signature: first what it **promises**,
then what it **assumes**.

```bm
type Path: string
type Outcome: ok | failed
type Shown: nothing | showing(outcome: Outcome)

platform Notifications {
  fn current(path: Path): Shown
  fn syncFailed(path: Path, outcome: Outcome): unit
    promises current(path) == showing(outcome = outcome)
    assumes "the system replaces a notification with the same identifier"
  fn clear(path: Path): unit
    promises current(path) == nothing
}
```

- **`promises`** is a condition that holds once the operation has run, read through
  its platform's **queries**, its operations with a result. It compares as an
  expression guarantee does ([Verification](./verification#contracts-as-expressions)),
  with `and` and `or`, and reads only the operation's parameters, the queries, numbers,
  text and the choices of what a side is compared with (C7). It is checked against the
  implementation, so it must read a query: a promise no query observes could never be
  checked, and is an error (C8), not a promise that holds by default.
- **`assumes`** is a sentence about the world that nothing can check, such as what
  the operating system does with a notification it has already shown. A reviewer
  verifies it by reading the implementation. It says something (C9).
- Only a platform's operations promise or assume (P38): a function's own body is
  proved, and states what it guarantees with `ensures`.

Writing a promise over the platform's own queries keeps the implementation free of
anything else: Buttermilk asks it for nothing but its operations.

## What reaches the agent

Both travel through the IR on each operation, `promises` as structured conditions and
`assumes` as text. Each target writes them on the operation in the interface it
generates, rewritten on every run, so the agent sees them whenever they change:

```
/**
 * Promises: once it has run, current(path) == showing(outcome = outcome). Its tests check this.
 * Assumes: the system replaces a notification with the same identifier. Nothing can check this; a reviewer reads the implementation for it.
 */
syncFailed(path: Path, outcome: Outcome): void;
```

## What reaches the reviewer

What nothing can check is handed to a person, and the language says exactly where to
look. `buttermilk review` lists each assumption and where it is declared:

```
Notifications.syncFailed (notes.bm:9): the system replaces a notification with the same identifier
```

Each target also writes `review.md` next to `generated/` on every run, naming the file
and method of the agent's implementation to read for each assumption. Everything else
is checked by the verifier, the promises' tests or the tests' snapshots, so a review
reads those methods, not the whole program.

## Rules

| ID | Rule |
| -- | ---- |
| C7 | A promise reads only its operation's parameters, its platform's queries, numbers, text and choices of what a side is compared with; the sides of a comparison have one type |
| C8 | A promise reads one of its platform's queries |
| C9 | An assumption says something |
| P37 | `promises` come before `assumes`; an assumption is in quotes |
| P38 | Only a platform's operation promises or assumes |

## Not built yet

Tests generated from each promise, which run sequences of calls against the agent's
implementation and report a broken promise with the shortest sequence that breaks it.
