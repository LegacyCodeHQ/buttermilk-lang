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

```bm
platform Console {
  fn print(value: any): unit
}

type Meters: int

let height: Meters = 3

platform Process {
  out type ExitCode: int
}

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
| `: unit` | What it returns: `unit`, or a type the file declares |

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
| C1 | A contract's name is not a type's, another contract's, or `Count` |
| C2 | A contract names each operation once |
| C3 | An operation names each parameter once |
| C4 | An operation returns `unit` or a type the file declares |
| M16 | A call's answer is taken with `let`, or dropped with `let _` |
| C5 | A parameter's type is `any`, or a type the file declares |

| B3 | `any` is only a contract operation's parameter's type |
| B4 | `unit` is only a contract operation's result |

A contract nothing needs is unused (U8), and so is an operation nothing calls
(U9): [Unused](./effects#unused).

## Operations that return a value

```bm
platform Users {
  fn find(id: UserId): User
}

entry fn handle(request: Request): Response needs { Users } {
  let user: User = Users.find(request.id)
  return (status = 200, body = user.name)
}
```

- **What it returns:** `unit`, or a declared type. Not `any`, which says nothing of
  what comes back, nor a primitive, which no value has.
- **Dropping its answer** is written on purpose, `let _: User = Users.find(id)`:
  the call is made and recorded, and its answer goes. A call left on its own line,
  `Users.find(id)`, is M16.
- **Where its call goes:** only as the whole value of a `let`, on its own line, and
  only in an entry point that needs the platform. A call is never nested in
  another value: each side effect has a line of its own, in the order the lines
  are, and every other value stays free of them.

### In tests

The check records calls in place of doing them, so a test gives the answer to each
call that returns a value ([Tests](./tests)):

```bm
test known {
  let ada: User = (id = 7, name = "Ada")
  Users.find(7) returns ada
  handle((id = 7))
}
```

- An answer is a line of the test, before its call to the entry point, among its
  `let`s; it may use them. Its values fit the operation's parameters, and what it
  returns fits the operation's result.
- Only an operation that returns a value takes an answer: `Console.print` records
  its call and needs none.
- A call's answer is found by its values: the same call gets the same answer. A
  call has one answer in a test. For `double` arguments, positive and negative
  zero match the same answer. The trace still records the sign of the actual
  argument and of the result.
- The checker runs each test, every value in it being known before it runs: a call
  with no answer is an error (X4), and so is an answer no call uses (U12). When
  Buttermilk has values not known in advance, this becomes an error of the run.
- The record shows the call, not its answer: `Users.find(7)`.

`main` asks for values as any entry point does: it runs only through its tests,
which answer its calls. M15 is gone.

## Running and checking

The generator writes only what is written in Buttermilk; an agent writes only the
implementations. Neither touches the other's files:

- **Generated files** are rewritten on every run. Nobody edits them.
- **An agent's files**, one per contract implementation, `ConsoleImpl`, are never
  touched by the generator.
- When a contract changes, the interface is rewritten, the language's compiler
  rejects an implementation that no longer fits, and an agent fixes it.

The generated program's entry point passes `ConsoleImpl` to `main`, by that name.

The Lean reference cannot know what an implementation does. It runs each test and
records each call instead, in Buttermilk's format, and what the entry point
returns last ([Tests](./tests)):

```
test runs
  main()
  Console.print(3)
  Console.print((x = 0, y = 0))
  returns 3
```

That recording is a program's observable behaviour. Each target is checked by
compiling its generated code with a `ConsoleImpl` that records calls the same way,
and comparing ([Targets](../targets/)).

## Not decided yet

- Whether `any` stays. Kept for now. The problem it leaves: a contract that takes
  `any` says less than it should. The agent implementing it must handle every type,
  the checker cannot tell whether a call makes sense, and the contract no longer
  describes the dependency exactly. Turning values into text was considered and
  refused: every type would need a conversion, written or given for free.
- Checking that an implementation behaves as its contract says; a compiler checks
  only its shape, as Kotlin's does an `actual`.
- Imports, so programs can share a contract.
