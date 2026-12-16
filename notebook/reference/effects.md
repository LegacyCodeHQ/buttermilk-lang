# Dependencies and effects

**Status:** Decided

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

- `Console` is built in, as `int` is.
- It can print a value of any type, written as Buttermilk writes values:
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
- `main` returns an `ExitCode`, built in as if every file declared
  `type ExitCode: int`. It returns any value of it: there is no rule of its own
  for exit codes ([Integers](../primitives/integers#exitcode)).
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
exit code; the program that printed every value goes away. Users run a program
through its target only. The Lean evaluator stays as what a program means, and a
test-only runner, `buttermilk-reference`, runs `main` with it so the targets can be
compared against it.

## Syntax

```bm
let a: Meters = 3

fn main(): ExitCode needs { Console } {
  let total: Meters = a + 1
  Console.print(total)
  return 0
}
```

| Part | Is |
| ---- | -- |
| `fn` | The keyword that starts a function, as in Blood and Rust |
| `main()` | The function's name; it takes nothing |
| `: ExitCode` | What it returns: `:` means "has type", as everywhere |
| `needs { Console }` | The services it needs, in braces as in Blood; left out when it needs none |
| `Console.print(total)` | A call, naming the service every time, as Blood does |
| `return 0` | The exit code, always the last step |

`fn`, `needs` and `return` are keywords. Steps are one per line, without `;`.

## Rules

| ID  | Rule |
| --- | ---- |
| M1  | The only function is `main` |
| M2  | A file has at most one `main` |
| M3  | `main` returns `ExitCode` |
| M4  | A need, or a call, names a service: `Console` is the only one |
| M5  | A function needs each service once |
| M6  | A call uses a service the function needs |
| M7  | A function uses every service it needs |
| M8  | A call names an operation of its service: `print` is the only one |
| M9  | `Console.print` takes a name or a part of one |
| M10 | A value in `main` is used only after it is declared |
| M11 | `main` declares each value once |
| M12 | A type does not take a built-in name: `Console`, `ExitCode` or `Unit` |

Within `main`, errors come in order: its name, its result, its needs, its steps in
order, its exit code, then each need it does not use. A second `main` (M2) is
reported after every declaration.

## Unused

Every declaration has a consumer: something in the program uses it. A
declaration nothing uses is an error, not a warning, so a program holds no code
that nothing uses.

| What | Is used when |
| ---- | ------------ |
| A type | A value, a part, an `op` line or `main` names it |
| A choice | A value is written with its tag |
| A part | Something reads it, `p.x`, or prints a value that holds it, nested parts too |
| A value | Another value, an operation's result or `main` names it |
| An operation | `+` or `-` is used on a value of its type |
| A value `main` declares | A later step, or `return`, names it |
| A parameter | The operation's result names it; `_` is for one it never uses |

Only what nothing uses is reported. What is used only by something unused is still
used, so removing one declaration can leave the next unused, one step at a time:

```bm
type Meters: int
let a: Meters = 1

fn main(): ExitCode {
  return 0
}
```

The first run reports `a` (U4). Once `a` is removed, the next reports `Meters`
(U1). It always ends, since nothing depends on itself (O8).

The rule is about a program, not a file. A program is one file today, so a file
without `main` reports everything it declares. Once a file can use another, a file
without `main` is fine when a program's `main` uses what it declares. M2 stays: a
file has at most one `main`.

Built-in types, such as `ExitCode`, are never unused.

A parameter that the result never uses is named `_`, as in Rust, Go and Kotlin:
`op Meters: + (a, _) = a`. `_` is never read (O5), and both parameters may be `_`.

| ID | Rule | Write instead |
| -- | ---- | ------------- |
| U1 | A type is used | Use it, or remove it |
| U2 | A type's choice is used: some value is written with its tag | Use it, or remove it |
| U3 | A part is read | Read it, or remove it |
| U4 | A value is used | Use it, or remove it |
| U5 | An operation is used | Use it, or remove it |
| U6 | A value `main` declares is used by a later step or its `return` | Use it, or remove it |
| U7 | A parameter is used by the operation's result | Rename it to `_` |

```
error[U4]: value `a` is never used
  at 2:5
  found: `a`
  write: use it, or remove it
```

U errors come after every other error, declaration by declaration in the order
they are written: a type, then its choices, then its parts; an `op` line's
operations, then its parameters.

`AllUsed` in
[`lean/Buttermilk/Valid.lean`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/Buttermilk/Valid.lean)
states U1–U7, and is part of `Valid`:

<<< lean:lean/Buttermilk/Valid.lean#used

## In Lean

`ValidMain` in
[`lean/Buttermilk/Valid.lean`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/Buttermilk/Valid.lean)
states M1–M12, and `check_eq_nil_iff` still proves the checker accepts exactly the
valid files. `Runs` says what running `main` prints and its exit code, and the
theorem is that every valid `main` runs:

<<< lean:lean/Buttermilk/Eval.lean#valid-runs

## Not decided yet

- Services a program declares itself, and functions other than `main`.
- Namespaces or aliases, so a file can use a name that is built in, such as
  `ExitCode`.
- Failures, `fails` in Blood.
