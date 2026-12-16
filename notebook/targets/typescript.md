# TypeScript

**Status:** Decided

`buttermilk-ts` turns a checked file's IR ([The IR](./ir)) into TypeScript that
Node runs. It is the first language Buttermilk transpiles to, and a tool of its
own, written in TypeScript, in `targets/typescript`; the `buttermilk` command only
writes the IR.

```
buttermilk ir meters.bm > meters.json
node targets/typescript/buttermilk-ts.ts meters.json > meters.ts
node meters.ts
```

`buttermilk ir` checks the file first: with errors, it prints them and exits 1.
`buttermilk-ts` refuses an IR version it does not know, and a program without
`main`, which has nothing to run; otherwise it writes the TypeScript to standard
output. Recent Node runs a `.ts` file directly.

## What the program does

The program runs `main` ([Dependencies and effects](../reference/effects)), gives
it Node's console, and exits with `main`'s exit code:

```bm
type Meters: int
op Meters: +
let a: Meters = 3
fn main(): ExitCode needs { Console } {
  let b: Meters = a + 4
  Console.print(b)
  return 0
}
```

prints `7` and exits with 0. `main` becomes a function, `$main`, that takes each
service it needs; the last lines give it the real one:

```ts
type $Console = { readonly print: (value: unknown) => void };

function $main(Console: $Console): number {
  const b: Meters = Meters_plus(a, 4 as Meters);
  Console.print(b);
  return 0;
}

// The console main is given.

declare const process: { exitCode: number };
process.exitCode = $main({ print: (value) => console.log(value) });
```

`Console.print` writes a value as Node does, with `console.log`: `3`,
`{ x: 3, y: 7 }`, `{ '$tag': 'circle', radius: 5 }`. Targets differ here on purpose
([Targets](./)): each prints as its language does. `$` cannot appear in a
Buttermilk name, so `$main`, `$show` and `$Console` clash with nothing, not even a
value named `main`.

## Test mode

`buttermilk-ts --test` writes the same program with another console, which prints
each value as the reference does: `3`, `(x = 3, y = 7)`, `circle(radius = 5)`. It
adds a `$show` function for that. It exists only so the check can compare
TypeScript with the reference; users never use it. The two modes differ only after
`// The console main is given.`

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

function Meters_plus(a: Meters, b: Meters): Meters { return (a + b) as Meters; }
function Point_plus(p: Point, q: Point): Point {
  return { x: Meters_plus(p.x, q.x), y: Meters_plus(p.y, q.y) };
}

const a: Meters = 3 as Meters;
const o: Point = Point_plus({ x: a, y: 1 as Meters }, { x: 2 as Meters, y: 2 as Meters });
```

- Each type keeps its name. `Meters` and `Celsius` are both numbers, and `tsc`
  still refuses one for the other.
- Every operation is a function, `Meters_plus` or `Point_minus`, so `+` always
  means the type's own. Buttermilk names have no `_`, so these never clash with
  one.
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

Left to TypeScript for now, to be revisited: a number is TypeScript's, which does not wrap ([Integers](../primitives/integers#overflow)). The tests keep sums within the range of an `int`.

## In Lean

What each value is comes from an evaluator in Lean, with whole numbers (`Int`), so
it agrees with TypeScript on every sum and difference, `3 - 5` included. The
theorem: every valid file evaluates, each value to a result with its type's shape,
a number, its parts, or one of its tags. The range of `int` waits for overflow.

<<< lean:lean/Buttermilk/Eval.lean#valid-evaluates

`Evaluates` says what a value is. The evaluator that computes it, `evalValue`, is
proved sound (`evalValue_sound`): whatever it gives is what `Evaluates` says.

Running `main` is `Runs`, and every valid `main` runs (`valid_runs`, on
[Dependencies and effects](../reference/effects#in-lean)).

TypeScript is not proved: it is tested by running it. `make typescript`, part of
`make check`, runs `buttermilk-ts`'s own tests, then for every file in
`targets/conformance/examples`:

1. `buttermilk ir`, then `buttermilk-ts` in both modes.
2. The two programs are the same before the console.
3. `tsc --strict` accepts both.
4. Test mode, run with Node, prints exactly what `buttermilk-reference` prints, the
   Lean evaluator running the IR's `main`, and exits with the same code. That
   runner is for tests only: users run a program through its target.
5. Normal mode prints what `targets/typescript/expected/<example>.out` holds,
   written once and reviewed, and exits with the reference's code.
