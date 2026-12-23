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
- **A contract** is what a dependency can do: a `Console` can print. A program
  declares its own ([Contracts](./contracts)).
- **An implementation** is one way of doing it: the real console, or a fake.
- **needs:** a function uses a contract. The compiler checks it.
- **provides:** a caller gives an implementation for a contract, for everything it
  calls.

Whether a dependency and an effect are one idea or two is left open: Buttermilk
starts with one simple example, printing, and adapts as it goes.

## Calls

- A call names a contract `main` needs, and one of its operations:
  `Console.print(height)`.
- It gives one value for each parameter, each fitting the parameter's type. A
  parameter of type `any` takes a value of any type.
- A value given is a declared value or a part of one: `a` or `p.x`. A literal or a
  sum has no type there, so it is named first.
- A call returns `unit`: it finishes, with nothing useful to give back, as
  Kotlin's `Unit` and Haskell's `()`. It is not `Nothing`, which never returns.
- Only an entry point calls contracts ([Functions](./functions)).

## `main`

- A program has at least one entry point (U13): `main`, or another such as
  `handle`. A library offers its functions through entry points, which is also how
  its tests reach them; there is no `export`. Effects are not allowed at the top
  level, which only declares, in any order: Buttermilk is not a scripting
  language.
- `main` is optional, and a program has at most one (M2). It is an entry point,
  marked `entry` (M14); other functions are on [Functions](./functions).
- `main` returns the program's exit code: an `out` platform type stored as `int`
  (M3). Nothing is built in for it; a program declares its own, usually
  `platform Process { out type ExitCode: int }`, and returns any value of it. What
  range of codes the platform keeps, 0 to 255 on most, is the implementing
  application's ([Integers](../primitives/integers#exitcode)).
- `main` takes at most one parameter (M14), of any type the program declares, and
  only if it uses it: `entry fn main(arguments: Arguments)`. Turning the
  platform's real arguments into it is the agent's wiring, as `toRequest` is for
  `handle`.
- `main` says what it needs, and an implementation is given to it: an agent's
  `ConsoleImpl` in each target, a recording of calls in a test. `main` never names
  an implementation, so a test can run it with a fake, as in Unison, Koka, Haskell
  and Roc.
- Its body is steps run in order, ending with what it returns.
- A need used but not declared is an error, and so is one declared but not used.
- `main` runs only through its tests, as every entry point does: `main()`, or
  `main(["build"])` ([Tests](./tests)).

## Scope

- `main` may declare its own values. Inside `main`, a value is used only after it
  is declared, as in Rust and TypeScript.
- A name in `main` may hide a top-level value of the same name; within `main`,
  each name is declared once.
- `op` parameters follow the same rule, so O5 no longer forbids a parameter named
  as a top-level value.

## Running

A program transpiles to a target, and users run it through its target only: the
agent wires `main` to the platform, and the program exits with what `main`
returns. The Lean evaluator stays as what a program means, and a test-only
runner, `buttermilk-reference`, runs each test with it, `main`'s too, so the
targets can be compared against it.

## Syntax

```bm unread
platform Console {
  fn print(value: any): unit
}

type Meters: int
op Meters: +

let a: Meters = 3

platform Process {
  out type ExitCode: int
}

entry fn main(): ExitCode needs { Console } {
  let total: Meters = a + 1
  Console.print(total)
  return 0
}
```

| Part | Is |
| ---- | -- |
| `entry fn` | `entry` marks an entry point; `fn` starts a function, as in Blood and Rust |
| `main()` | The function's name; it takes nothing here, or one parameter |
| `: ExitCode` | What it returns, the program's exit code: `:` means "has type", as everywhere |
| `needs { Console }` | The contracts it needs, in braces as in Blood; left out when it needs none |
| `Console.print(total)` | A call, naming the contract every time, as Blood does |
| `return 0` | What it returns, always the last step |

`fn`, `needs` and `return` are keywords. Steps are one per line, without `;`.

## Rules

| ID  | Rule |
| --- | ---- |
| M1  | Gone: other functions exist ([Functions](./functions)) |
| M2  | A file has at most one `main` |
| M3  | `main` returns an `out` platform type stored as `int`: the program's exit code |
| M4  | A need, or a call, names a contract the file declares |
| M5  | A function needs each contract once |
| M6  | A call uses a contract the function needs |
| M7  | A function uses every contract it needs |
| M8  | A call names an operation of its contract |
| M9  | A call gives one value for each parameter, each a name or a part of one that fits the parameter's type |
| M10 | A value in `main` is used only after it is declared |
| M11 | `main` declares each value once |
| M12 | A type does not take a built-in name: `Count` |
| M14 | `main` is an entry point that takes at most one parameter |

Within `main`, errors come in order: its name, its result, its needs, its steps in
order, its exit code, then each need it does not use. A second `main` (M2) is
reported after every declaration.

## Unused

Every declaration has a consumer: something in the program uses it. A
declaration nothing uses is an error, not a warning, so a program holds no code
that nothing uses.

| What | Is used when |
| ---- | ------------ |
| A type | A value, a part, a list, an `op` line or a function names it |
| A choice | A value is written with its tag, or that choice can arrive from outside the program |
| A part | Something reads it, `p.x`, prints a value that holds it, or an entry point returns one, nested parts too |
| A value | Another value, an operation's result or `main` names it |
| An operation | `+` or `-` is used on a value of its type |
| A value `main` declares | A later step, or `return`, names it |
| A parameter | The operation's result names it; `_` is for one it never uses |
| A contract | A function needs it |
| An operation of a contract | A call names it |

Only what nothing uses is reported. What is used only by something unused is still
used, so removing one declaration can leave the next unused, one step at a time:

```bm
type Meters: int

let a: Meters = 1

platform Process {
  out type ExitCode: int
}

entry fn main(): ExitCode {
  return 0
}
```

The first run reports `a` (U4). Once `a` is removed, the next reports `Meters`
(U1). It always ends, since nothing depends on itself (O8).

The rule is about a program, not a file. A program is one file today, and it has
an entry point (U13): without one, nothing in it is used. Once a file can use
another, a file without an entry point is fine when a program's entry points use
what it declares. M2 stays: a file has at most one `main`.

What an entry point returns leaves the program, so its caller reads it, and the
program cannot see how. Every part inside the result counts as read, through
choices, lists and nested parts:

```bm
type Day: int
type SpareDays: int
type Slack: noWait | spare(days: SpareDays)

fn daysBetween(last: Day, day: Day): SpareDays
  unwraps Day, SpareDays
{
  return SpareDays(day - last)
}

entry fn launchSlack(last: Day, launchDay: Day, waits: Waits): Slack {
  return match waits {
    no => noWait
    yes => spare(days = daysBetween(last, launchDay))
  }
}

type Waits: yes | no
```

Nothing here reads `days`; the caller does, as `out` platform types already
allow ([Platform types](./platform-types)). The result's choices still need a
source (U2), since the caller reads the result and does not make it. A part that
only a parameter or an inner function's result holds must still be read.

Built-in types, such as `Count`, are never unused.

A parameter that the result never uses is named `_`, as in Rust, Go and Kotlin:
`op Meters: + (a, _) = a`. `_` is never read (O5), and both parameters may be `_`.

| ID | Rule | Write instead |
| -- | ---- | ------------- |
| U1 | A type is used | Use it, or remove it |
| U2 | A type's choice has a source: the program constructs it, an entry point receives it, or a platform call returns it | Supply it, or remove it |
| U3 | A part is read: by the program, by printing, or by the caller an entry point returns it to | Read it, or remove it |
| U4 | A value is used | Use it, or remove it |
| U5 | An operation is used | Use it, or remove it |
| U6 | A value `main` declares is used by a later step or its `return` | Use it, or remove it |
| U7 | A parameter is used by the operation's result | Rename it to `_` |
| U8 | A contract is needed | Use it, or remove it |
| U9 | An operation of a contract is called | Use it, or remove it |
| U13 | A program has an entry point | Mark a function the platform calls `entry` |
| U15 | A type a function `unwraps` is converted to or unwrapped in its body ([Conversions](./conversions)) | Remove it from `unwraps` |

```
error[U4]: value `a` is never used
  at 2:5
  found: `a`
  write: use it, or remove it
```

U errors come after every other error, declaration by declaration in the order
they are written: a type, then its choices, then its parts; an `op` line's
operations, then its parameters; a contract, then its operations.

`AllUsed` in
[`lean/Buttermilk/Valid.lean`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/Buttermilk/Valid.lean)
states U1–U13, and is part of `Valid`:

<<< lean:lean/Buttermilk/Valid.lean#used

## In Lean

`ValidFn` in
[`lean/Buttermilk/Valid.lean`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/Buttermilk/Valid.lean)
states M3 and M14, and `check_eq_nil_iff` still proves the checker accepts exactly
the valid files. Nothing runs on its own, so what is proven is about tests:
`RunsTest` says what running a test records, and `StopsTest` that it stops at a
call that asks for a value no answer gives. Every test of a valid program does one
or the other, and the checker runs each test and reports the second as X4:

<<< lean:lean/Buttermilk/Eval.lean#valid-tests-run

## Not decided yet

- Namespaces or aliases, so a file can use a name that is built in, such as
  `Count`.
- Failures, `fails` in Blood.
