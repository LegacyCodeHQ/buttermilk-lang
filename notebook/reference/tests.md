# Tests

**Status:** Decided

## The problem

The check runs every example in each target and compares what it does with the
reference. `main` takes nothing, so it runs as it is. An entry point that takes a
value, `handle(request: Request)`, needs one given to it: without that, it is only
compiled, and a target could return the wrong `Response` with no check noticing.

## A test

A test plays the part of the platform: it gives an entry point its values, once.

```bm unread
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
  functions' names, and is declared once.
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

Each target runs the same test, with the check's own wiring in place of
`agent/handle`, and its recorders in place of each contract's implementation; it
must record exactly the same lines.

## Not decided yet

- `main` in tests: for now it runs as it does today, and a test cannot call it.
