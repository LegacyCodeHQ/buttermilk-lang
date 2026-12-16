# TypeScript

**Status:** Decided

`buttermilk ts` turns a checked file into TypeScript that Node runs. It is the
first language Buttermilk transpiles to: proof that what the language says can run
today. Rust comes later.

```
buttermilk ts meters.bm > meters.ts
node meters.ts
```

`buttermilk ts` checks the file first. With errors, it prints them and exits 1, as
`buttermilk check` does; otherwise it writes the TypeScript to standard output.
Recent Node runs a `.ts` file directly.

## What the program does

Buttermilk has no `main` and no printing yet, so the program prints every
top-level value, in the order the file declares them, written as Buttermilk
values:

```bm
let a: Meters = 3
let b: Meters = a + 4
let p: Point = (x = a, y = b)
```

prints

```
a = 3
b = 7
p = (x = 3, y = 7)
```

## What it becomes

```bm
type Meters: u8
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
it uses, the order O8's dependencies give. Printing still follows the file's
order. Types and functions stay in the file's order: TypeScript does not mind
where those are declared.

## Names

A name that is a TypeScript reserved word, such as `new` or `class`, gets a `_`
after it: `const new_ = …`. Buttermilk names have no `_`, so this clashes with
nothing. Part names need nothing: `p.new` and `{ new: 1 }` are fine. Printing uses
the name as written: `new = 1`.

Every generated file ends with `export {}`, which makes it a module. A module has
its own names, so a type such as `type Map: u8` does not clash with TypeScript's
own `Map`, as it would in a script.

## Overflow

Not handled yet: a number is TypeScript's, and the tests keep sums within 0–255.

## In Lean

What each value is comes from an evaluator in Lean, with whole numbers (`Int`), so
it agrees with TypeScript on every sum and difference, `3 - 5` included. The
theorem: every valid file evaluates, each value to a result with its type's shape,
a number, its parts, or one of its tags. The range of `u8` waits for overflow.

<<< lean:lean/Buttermilk/Eval.lean#valid-evaluates

`Evaluates` says what a value is. The evaluator that computes it, `evalValue`, is
proved sound (`evalValue_sound`): whatever it gives is what `Evaluates` says.

TypeScript is not proved: the tests run `tsc` on what `buttermilk ts` writes, run
it with Node, and compare what it prints with what the Lean evaluator gives.
`buttermilk eval <file>` prints the Lean evaluator's results the way the program
prints them, so the two can be compared line for line. `make typescript` does this
for every file in `targets/typescript/examples`, and runs as part of `make check`.
