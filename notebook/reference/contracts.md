# Contracts

**Status:** Decided

## The idea

A dependency is a contract. Buttermilk declares it; each platform implements it.
This is Kotlin Multiplatform's `expect` and `actual`: the contract is the
`expect`, and each target's implementation is an `actual`.

- **Buttermilk owns the contract:** its name, its operations, and their types.
- **Each target writes it as an interface.**
- **An agent writes the implementation,** for each platform, in its own file. It is
  never transpiled.

Buttermilk has no standard library. `Console` is not built in: a program that
prints declares it.

## Who declares a contract

The code that needs it, as a port in hexagonal architecture: dependency
inversion. `main` needs something that prints, so the program declares `Console`.
A contract nothing needs is unused (U8), as any other declaration.

## Syntax

```bm unread
contract Console {
  fn print(value: any): unit
}

type Meters: int
let height: Meters = 3

entry fn main(): ExitCode needs { Console } {
  Console.print(height)
  return 0
}
```

| Part | Is |
| ---- | -- |
| `contract Console` | The keyword `contract`, then the contract's name, capitalised as a type's (T3) |
| `fn print(value: any): unit` | An operation: written like `fn main`, without a body |
| `value: any` | A parameter: `any`, or a type the file declares |
| `: unit` | What it returns: `unit` only, for now |

`any` and `unit` are primitives, as `int` and `string` are, and belong to the
boundary: `any` only as a contract operation's parameter (B3), `unit` only as its
result (B4). Neither is a type a value can have, so neither appears in a value, a
part, a function or a declared type. A pure function receiving `any` could do
nothing with it, and one returning `unit` would do nothing at all.

An operation takes zero or more parameters. A call gives one value for each, in
order, and each value fits its parameter's type: `Log.write(level, line)`.

## Rules

| ID | Rule |
| -- | ---- |
| C1 | A contract's name is not a type's, another contract's, or `ExitCode` |
| C2 | A contract names each operation once |
| C3 | An operation names each parameter once |
| C4 | An operation returns `unit` |
| C5 | A parameter's type is `any`, or a type the file declares |

| B3 | `any` is only a contract operation's parameter's type |
| B4 | `unit` is only a contract operation's result |

A contract nothing needs is unused (U8), and so is an operation nothing calls
(U9): [Unused](./effects#unused).

## Running and checking

The generator writes only what is written in Buttermilk; an agent writes only the
implementations. Neither touches the other's files:

- **Generated files** are rewritten on every run. Nobody edits them.
- **An agent's files**, one per contract implementation, `ConsoleImpl`, are never
  touched by the generator.
- When a contract changes, the interface is rewritten, the language's compiler
  rejects an implementation that no longer fits, and an agent fixes it.

The generated program's entry point passes `ConsoleImpl` to `main`, by that name.

The Lean reference cannot know what an implementation does. It records each call
instead, in Buttermilk's format, and the exit code last:

```
Console.print(3)
Console.print((x = 0, y = 0))
exit 3
```

That recording is a program's observable behaviour. Each target is checked by
compiling its generated code with a `ConsoleImpl` that records calls the same way,
and comparing ([Targets](../targets/)).

## Not decided yet

- An operation returning a declared type: a call would be a value,
  `let t: Time = Clock.now()`, and checks would need the answers each call gives.
- Whether `any` stays. Kept for now. The problem it leaves: a contract that takes
  `any` says less than it should. The agent implementing it must handle every type,
  the checker cannot tell whether a call makes sense, and the contract no longer
  describes the dependency exactly. Turning values into text was considered and
  refused: every type would need a conversion, written or given for free.
- Checking that an implementation behaves as its contract says; a compiler checks
  only its shape, as Kotlin's does an `actual`.
- Imports, so programs can share a contract.
