# Tests

**Status:** Decided

## The problem

The check runs every example in each target and compares what it does with the
reference. `main` takes nothing, so it runs as it is. An entry point that takes a
value, `handle(request: Request)`, needs one given to it: without that, it is only
compiled, and a target could return the wrong `Response` with no check noticing.

## A test

A test plays the part of the platform: it gives an entry point its values, once.

```bm
entry fn handle(request: Request): Response {
  return (status = 200, body = request.body)
}

test hello {
  let greeting: Request = (body = "hi")
  handle(greeting)
}
```

- **`test name { … }`** is a declaration in the program's own file, anywhere a
  top-level declaration can be. Its name follows the rules for values' and
  functions' names. Two tests do not share a name; a test may share one with a
  function or value, since nothing refers to a test: `test handle` is fine.
- **Its body:** any number of `let`s, each used, then exactly one call to an entry
  point other than `main`, which ends it. A test returns nothing.
- **What only a test can do:** call an entry point, and make an `in` platform
  value, such as a `Request`. A program does neither: the platform does both, and
  a test stands in for it. Every other rule holds.
- **Its uses do not count:** a value, type or function that only tests use is
  unused. A test declares its own values. Removing every test leaves nothing
  unused.
- **Targets skip tests:** nothing of a test is in `generated/` or `agent/`. The IR
  carries tests, for the check.

## Running a test

The reference records each test: its name, the call with its values, each
contract call in turn, and what the entry point returns.

```
test hello
  handle((body = "hi"))
  Console.print("hi")
  returns (status = 200, body = "hi")
```

Each target runs the same tests from `tests/`, a third folder the target writes on
every run, next to `generated/` and `agent/`, and owns as it owns `generated/`:

- **Recorders:** an implementation of each contract that records each call,
  `Console.print("hi")`, in place of doing it.
- **A runner:** it runs `main` with the recorders, then each test, building the
  test's values as Buttermilk's own types, calling the entry point, and recording
  what it returns; then exits with `main`'s exit code. It prints what the
  reference prints.

A test checks the generated code from boundary to boundary: its whole path runs,
and both edges are replaced, the platform by the test's values and each contract
by a recorder. The agent's conversions, its framework and real services are not
in it: a test against a real server is the agent's own.

## Errors

| ID | When | Message | Fix |
| --- | --- | --- | --- |
| X1 | Two tests share a name | `hello` is already a test | rename one |
| X2 | A test calls no entry point | a test must call an entry point | end the test with a call, such as `handle(…)` |
| X2 | A test calls two | a test can have only one call to an entry point | move this call into a test of its own |
| X3 | A test calls `main` | a test cannot call `main`, which runs on its own | call another entry point |
| X4 | A call has no answer in the test | `Users.find(8)` has no answer in `known` | add `Users.find(8) returns …` to the test |
| X5 | An answer to an operation that returns nothing | `Console.print` returns nothing, so it takes no answer | remove this answer |
| X6 | A second answer to one call | `Users.find(7)` already has an answer in `known` | remove this answer |
| U12 | An answer no call uses | the answer to `Users.find(9)` is never used in `known` | remove it, or give the call it answers |

A test's body holds only `let`s and calls; anything else, such as `return`, is a
reading error, P28: expected `let` or a call to an entry point in a test.

A `let` after the call is used by nothing, so the unused rules report it. F5's fix
says only a `test` calls an entry point; B2's, to make the value in a `test` or
receive it as an entry point's parameter.

## In the IR

`tests` is a list next to `functions`: each test's `name`, its `steps`, shaped as
a function's, and its `call`, shaped as any call. Targets write nothing for it;
the check reads it.

## Not decided yet

- `main` in tests: for now it runs as it does today, and a test cannot call it.
