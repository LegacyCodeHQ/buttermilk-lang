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

  fn clear(path: Path): unit
    promises current(path) == nothing

  fn syncFailed(path: Path, outcome: Outcome): unit
    promises current(path) == showing(outcome = outcome)
    assumes "the system replaces a notification with the same identifier"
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
- A query a promise reads is used, even if the program never calls it: the promise's
  tests call it and compare what it answers whole, so its type and every part of it
  count as used and read.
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

## The promises' tests

Each target generates, on every run, tests that check each promise against the agent's
implementation: `tests/promises.ts` (`node tests/promises.ts`), `agent/promises_test.go`
(`go test ./agent`), `agent/PromiseTests.java` (`java agent.PromiseTests`),
`agent/tests/promises.rs` (`cargo test -p points-agent` for `points.bm`),
`agent/promises/main.swift` (`swift run PointsPromises`) and `agent/bin/promises.dart`
(`dart run points_agent:promises`). They run the implementation
itself, not a recorder.

For each promise they try every sequence of earlier calls to the platform, shortest
first, up to two calls, then the operation with each sample of its arguments, and read
the promise through the queries. Samples are each choice of a type and a few values of
each other type. Because shorter sequences come first, the first that breaks the promise
is the shortest, and it is reported, blaming the implementation:

```
PromiseBroken: Notifications.syncFailed broke its promise
  promise: once it has run, current(path) == showing(outcome = outcome)
  blaming: the implementation, agent/notifications-impl.ts (NotificationsImpl.syncFailed)
  calls:
    1. syncFailed("a", ok)
    2. syncFailed("a", failed)
  then:
    current("a") -> showing(outcome = ok)
  so: it does not hold
  (assuming the promise is right; if it cannot be kept, tell whoever wrote it)
```

The run exits with 1. An implementation that throws is reported the same way. When
every promise holds, it prints how many were checked and exits with 0. The last line is
the third party to blame: a promise that cannot be kept goes back to whoever wrote it,
not around it.

Each target's check runs these tests against an implementation of
`targets/conformance/examples/promises.bm` that keeps its promises and one that breaks
one, and the broken one must be reported exactly as expected.
