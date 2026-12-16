# Dependencies and effects

**Status:** Proposed

The concepts are decided; the syntax is not. Examples below are sketches.

## The goal

A program needs side effects to be useful. Buttermilk pushes them to the edges and
makes them visible: most code is pure, and what touches the outside world says so
in its signature. This is functional core, imperative shell, and ports and
adapters, enforced by the type system: an effect system, as in Blood, Koka,
Unison and Haskell.

## Concepts

- **A dependency** is something a function uses but does not create, such as a
  console or a clock. Its caller decides which one it gets: the real one, or a
  fake in a test.
- **A side effect** is anything a function does beyond computing its result.
- **A service** is what a dependency can do: a `Console` can print.
- **An implementation** is one way of doing it: the real console, or a fake.
- **needs:** a function uses a service. The compiler checks it.
- **provides:** a caller gives an implementation for a service, for everything it
  calls.

Whether a dependency and an effect are one idea or two is left open: Buttermilk
starts with one simple example, printing, and adapts as it goes.

## Printing

- `Console` is built in, as `u8` is.
- It can print a value of any type, written as `buttermilk eval` writes values:
  `3`, `(x = 3, y = 7)`, `circle(radius = 5)`.
- Printing returns `Unit`: it finishes, with nothing useful to give back, as
  Kotlin's `Unit` and Haskell's `()`. It is not `Nothing`, which never returns.
- What is printed is a declared value or a part of one: `a` or `p.x`. A literal or
  a sum has no type there, so it is named first.

## `main`

- A runnable file has one entry point, `main`, the program's only edge. Effects
  are not allowed at the top level, which only declares, in any order: Buttermilk
  is not a scripting language.
- A file without `main` is still valid; it cannot be run.
- `main` returns an `ExitCode`, built in and stored as a `u8`, as Blood's `main`
  returns a `u8`.
- `main` says what it needs, and the runtime provides it: Node's `console.log` for
  the TypeScript target, a console that collects lines for the Lean evaluator.
  `main` never names the real console, so a test can run it with a fake, as in
  Unison, Koka, Haskell and Roc.
- Its body is steps run in order, ending with the exit code.
- A need used but not declared is an error, and so is one declared but not used.
- `main` is the only function for now.

## Scope

- `main` may declare its own values. Inside `main`, a value is used only after it
  is declared, as in Rust and TypeScript.
- A name in `main` may hide a top-level value of the same name; within `main`,
  each name is declared once.
- `op` parameters follow the same rule, so O5 no longer forbids a parameter named
  as a top-level value.

## Running

A file with `main` transpiles to a program that runs `main` and exits with its
exit code. The program that printed every value goes away; `buttermilk eval` still
prints every value.

## Not decided yet

- The syntax of all of the above.
- Services a program declares itself, and functions other than `main`.
- Failures, `fails` in Blood.
