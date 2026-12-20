# TypeScript

**Status:** Decided

`buttermilk-ts` turns a checked file's IR ([The IR](./ir)) into TypeScript that
Node runs. It is the first language Buttermilk transpiles to, and a tool of its
own, written in TypeScript, in `targets/typescript`; the `buttermilk` command only
writes the IR.

```
buttermilk ir meters.bm > meters.json
node targets/typescript/buttermilk-ts.ts meters.json out
node out/tests/run.ts
```

`buttermilk ir` checks the file first: with errors, it prints them and exits 1.
`buttermilk-ts` refuses an IR version it does not know; otherwise it writes `out/generated/`, a module for each `.bm` file of the
program, `points.ts` for `points.bm`, each importing what the files before it
export, `builtin.ts` for the built-in types and `show`, and `index.ts`, its entry point, which
exports them all for `tests/` and `agent/` to import; and `out/tests/run.ts`,
rewritten on every run, and `out/agent/`, a file only where none is
([Generated and agent code](./#generated-and-agent-code)). Recent Node runs a
`.ts` file directly. `tests/run.ts` runs the program's tests; the program itself
runs once the agent has written the conversions in `agent/main.ts`.

## What the program does

```bm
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
  let b: Meters = a + 4
  Console.print(b)
  return 0
}
```

`generated/` imports nothing from outside itself. A contract is an exported interface,
with `any` as `unknown`; each entry point is an exported function that takes the
contracts it needs, then its parameters:

```ts
export interface Console { print(value: unknown): void }

export function main(Console: Console): ExitCode {
  const b: Meters = plusMeters(a, 4 as Meters);
  Console.print(b);
  return 0 as ExitCode;
}
```

`agent/console-impl.ts` is a placeholder the agent writes:

```ts
// agent/console-impl.ts
import type { Console } from "../generated/index.ts";

export class ConsoleImpl implements Console {
  print(value: unknown): void {
    throw new Error("Console.print is not written yet");
  }
}
```

Each entry point gets a file in `agent/`, `main` too: `agent/handle.ts` holds a
placeholder for each conversion between a platform type and the platform's own,
`toRequest` and `fromResponse`, for the agent to write and to call `handle` from
its platform. `agent/main.ts` is filled in: it calls `main` with each contract's
implementation and the process's arguments, and exits with what it returns. The
agent writes only its conversions:

```ts
export function toArguments(incoming: readonly string[]): Arguments {
  throw new Error("toArguments is not written yet");
}

export function fromExitCode(exitCode: ExitCode): number {
  throw new Error("fromExitCode is not written yet");
}

process.exitCode = fromExitCode(main(new ConsoleImpl(), toArguments(process.argv.slice(2))));
```

Types, values, operations and functions are exported, so the agent's code and
`tests/run.ts` can name them. `tests/run.ts` holds a recorder for each contract,
`ConsoleRecorder`, and runs each test ([Tests](../reference/tests)). `generated/` also exports
`show`, written from the IR's types, which writes a value as Buttermilk does:
`(x = 3, y = 7)`. Node's own printing gives `{ x: 3, y: 7 }`. A value, function or
parameter named `show`, or like an operation's function, `plusMeters`, gets `_`
after it: `show_`. A type or contract named like
an implementation, `ConsoleImpl`, gets `_` after it.

`tests/run.ts` imports `generated/` as `generated`, names what it declares as
`generated.Meters`, and keeps each test's values in a method of its own, so no
name of the runner meets one of the program's.

## What it becomes

```bm
type Meters: int
op Meters: +

type Point: (x: Meters, y: Meters)
op Point: + (p, q) = (x = p.x + q.x, y = p.y + q.y)

let a: Meters = 3
let o: Point = (x = a, y = 1) + (x = 2, y = 2)
```

becomes

```ts
type Meters = number & { readonly __type: "Meters" };
type Point = { readonly x: Meters; readonly y: Meters };

function plusMeters(a: Meters, b: Meters): Meters { return (a + b) as Meters; }
function plusPoint(p: Point, q: Point): Point {
  return { x: plusMeters(p.x, q.x), y: plusMeters(p.y, q.y) };
}

const a: Meters = 3 as Meters;
const o: Point = plusPoint({ x: a, y: 1 as Meters }, { x: 2 as Meters, y: 2 as Meters });
```

- Each type keeps its name. `Meters` and `Celsius` are both numbers, and `tsc`
  still refuses one for the other.
- Every operation is a function, `plusMeters` or `minusPoint`, so `+` always
  means the type's own. A Buttermilk name written like one gets `_` after it.
- Values are `const` and parts `readonly`: values do not change.

A type with choices is a union, each choice marked by `$tag`:

```bm
type Shape: circle(radius: Meters) | dot

let s: Shape = circle(radius = 5)
let d: Shape = dot
```

```ts
type Shape =
  | { readonly $tag: "circle"; readonly radius: Meters }
  | { readonly $tag: "dot" };

const s: Shape = { $tag: "circle", radius: 5 as Meters };
const d: Shape = { $tag: "dot" };
```

A part may be named `tag`, and no Buttermilk name can have `$`, so `$tag` never
clashes with a part.

## Order

A value may use one declared after it, but TypeScript's `const` cannot be used
before its line. The `const` lines come in an order where each value follows what
it uses, the order O8's dependencies give. Types and functions stay in the file's order: TypeScript does not mind
where those are declared.

## Names

A name that is a TypeScript reserved word, such as `new` or `class`, gets a `_`
after it: `const new_ = …`. Buttermilk names have no `_`, so this clashes with
nothing. Part names need nothing: `p.new` and `{ new: 1 }` are fine. Printing uses
the name as written: `new = 1`.

Every generated file ends with `export {}`, which makes it a module. A module has
its own names, so a type such as `type Map: int` does not clash with TypeScript's
own `Map`, as it would in a script.

## Overflow

An `int` addition uses TypeScript's `number` addition. It does not wrap at
the signed 32-bit boundary, so `2147483647 + 1` gives `2147483648`.
Portable addition tests keep the sum within the signed 32-bit range.
[Integer overflow](../primitives/integers#overflow)

## Exact integer addition

A primitive `int` addition emits `(a + b)` with a TypeScript type assertion.
The assertion erases at runtime. If both input integers and their mathematical
sum fit the signed 32-bit range, the emitted addition and the IR observe the
same integer.

The Lean model represents finite binary64 integers by their normalized
53-bit significand and exponent, with zero observed as an integer. It proves
that signed 32-bit integers fit that representation. In round-to-nearest
addition, an exactly representable sum has distance zero. The proof compares
that integer result with the IR's primitive addition rule. JavaScript's
runtime arithmetic is governed by
[ECMAScript Number addition](https://tc39.es/ecma262/2026/multipage/ecmascript-data-types-and-values.html#sec-numeric-types-number-add).

The target regression checks the emitted expression and exercises it at both
signed 32-bit endpoints. The proof covers integer observations under the stated
bounds. Overflow remains target-owned, and other target expressions are
covered by their conformance tests.

## Checking the emitted lease match

For the lease match example, the target gate compares the emitted TypeScript
module with a reference rendering of a small match model defined in Lean.
The same model supplies the arm labels, field reads, and return tags for
the IR proof. The source fixture is checked against that IR shape.

For any valid lease value, the model and IR give the same return tag and
ordered sequence of calls. The empty arm makes no calls. The held arm sends
the ID followed by the expiry from the matched value. This check covers one
emitted module and assumes ordinary tagged objects and a print operation
that returns normally. Other TypeScript output is exercised by conformance.

## Checking emitted matches

The TypeScript gate derives the expected behavior from checked IR and
compares it with the parsed generated function. The check follows
immutable locals initialized from parameters, other locals, and field
reads. A match may use a choice parameter or a local choice. Within an
arm the checker follows the switch's binding for that particular value.

The check compares binding initializers, the selected subject, case labels,
the order and arguments of void platform calls, and each returned value.
It compares parsed expressions and ignores type annotations and formatting.
The conformance suite also runs the generated programs. The lease fixture
retains its Lean proof and reference rendering. The delivery fixture binds
its choice from a record before matching and returns a field from each arm.

The checker recurses into match arms, including the selections introduced
by lowering `if` and `else if`. It checks the comparison operator and each
operand in its original position. It checks that the result becomes the
`holds` or `fails` tag and that each case contains the corresponding
body. The Reporter `liveLease` function is required coverage. It matches
a local lease, follows fields through the outer match binding, and then
runs the revision, lease ID, and expiry guards in their original order.

## In Lean

What each value is comes from an evaluator in Lean, with whole numbers (`Int`), so
it agrees with TypeScript on every sum and difference, `3 - 5` included. The
theorem: every valid file evaluates, each value to a result with its type's shape,
a number, its parts, or one of its tags. For `int` addition the reference
shares TypeScript's result at the signed 32-bit overflow boundary.

<<< lean:lean/Buttermilk/Eval.lean#valid-evaluates

`Evaluates` says what a value is. The evaluator that computes it, `evalValue`, is
proved sound (`evalValue_sound`): whatever it gives is what `Evaluates` says.

Running a test is `RunsTest`, and every test of a valid program runs, or stops at
a call no answer gives (`valid_tests_run`, on
[Dependencies and effects](../reference/effects#in-lean)).

TypeScript is not proved: it is tested by running it. `make typescript`, part of
`make check`, runs `buttermilk-ts`'s own tests, then for every file in
`targets/conformance/examples` and `targets/conformance/Reporter`:

1. `buttermilk ir`, then `buttermilk-ts`.
2. `tsc --strict` accepts `generated/` with `tests/`, and `generated/` with
   `agent/`'s placeholders.
   Each example is a project of ES modules (`"type": "module"`), as Node runs it.
3. `tests/run.ts`, run with Node, prints exactly what `buttermilk-reference`
   records, the Lean evaluator running each of the IR's tests, and exits as it
   does.
   That runner is for tests only: users run a program through its target.
