# Values

**Status:** Decided

A value declaration names a value of a type, an instance of it:

```bm
type Celsius: int

let room: Celsius = 25
```

Read it as "`room` is a `Celsius`, and its value is 25".

## Syntax

```bm
let name: Type = value
```

| Part    | Is                                          |
| ------- | ------------------------------------------- |
| `let`   | The keyword that starts a value declaration |
| `name`  | The value's name                            |
| `:`     | "Is a", as in `type Celsius: int`            |
| `Type`  | The value's type; it is always written      |
| `=`     | "Holds"                                     |
| `value` | A value of that type: a literal, or one built from other values ([Operations](./operations)) |

## A literal takes its type from where it is written

A literal has no type of its own. `25` is not an `int` or any other type until its
context says which type it is. In `let room: Celsius = 25`, the annotation says
`Celsius`, so `25` is read as a `Celsius` and must fit in an `int`.

This is the one rule for every value: its type comes from its context, never from
the literal. In type theory this is _checking_: a type flows down into the value,
rather than being worked out from it. No inference is needed.

A literal with no context to give it a type is an error.

A [decimal literal](../primitives/floating-point-numbers) such as `-2.75`
fits a type stored as `double`. Use `2.0` for a whole value of that type.
The decimal point distinguishes it from an integer literal.

## Evaluation order

When an expression has several pieces to evaluate, each piece finishes before
the next begins, from left to right as written. This applies to function
arguments, list items, named parts, and operator operands. A
[match](./match) evaluates only the selected arm.
The planned [conditional expression](./operations#string-comparisons-and-conditionals)
also evaluates only the selected branch.

## Value names

A value name starts with a lowercase ASCII letter and continues with ASCII letters
and digits, in camel case where it has several words:

```
ValueName = Lower { Upper | Lower | Digit }
```

| Valid             | Invalid            | Why invalid         |
| ----------------- | ------------------ | ------------------- |
| `room`            | `Room`             | Starts uppercase    |
| `roomTemperature` | `room_temperature` | Has an underscore   |
| `x2`              | `2x`               | Starts with a digit |

A type's name starts uppercase and a value's lowercase, so the first letter tells
them apart. The names of a type's parts follow the same rule (Types, T6).

## Rules

| ID  | Rule                                                                                  | Why                                                  | Write instead                           |
| --- | ------------------------------------------------------------------------------------- | ---------------------------------------------------- | --------------------------------------- |
| V1  | A value name starts with a lowercase ASCII letter, then has only ASCII letters and digits | Values read apart from types, whose names start uppercase | `let room: Celsius = 25`, not `let Room: Celsius = 25` |
| V2  | No two values have the same name | A name must say which value it means | A different name, or remove the repeat |
| V3  | A value gives exactly the parts its type declares, each once, in the declared order | There are no default values yet, and one order reads the same everywhere | `(x = 3, y = 0)`, not `(x = 3)`, `(y = 0, x = 3)` or `(x = 3, y = 0, z = 1)` |
| V4  | A value's type must be declared in the file | A name that no declaration gives means nothing | Declare it, `type Kelvin: int`, or use a declared type |
| V5  | A value must fit its type: a number in its range for a single-value type, parts for a type with parts, and one of its tags for a type with choices | A value is checked against its type, and nothing else | `let room: Celsius = 25`, not `256`; `let p: Point = (x = 3, y = 0)`, not `3`; `let l: Light = on`, not `dim` |
| V6  | A copy, `(m with day = 12)`, copies a name, or a part of one, of the expected type, which has parts. It gives at least one part, each at most once, in any order, and keeps at least one part from the original | A copy keeps part of the original and identifies every replacement by its name | `(m with day = 12)`, not `(m with days = 12)`; `(name = "Beta", day = 12)` when every part changes |

As with types (T4), the first declaration of a name is the value, and each later
declaration with that name gets V2, pointing back to the first. A value and a type
can never share a name, since one starts lowercase and the other uppercase.

## Where values are declared

Values are declared at the top level of a file, beside types. There is nowhere
else yet: functions come later.

## Values do not change

A value never changes after it is declared: `room` is 25 for as long as it exists.
Elm and Roc work the same way, and Rust does unless a value is marked `mut`.

## Types with several parts

A type may hold several named parts. Its value names each part with `=`, in
parentheses:

```bm
type Meters: int
type Point: (x: Meters, y: Meters)

let origin: Point = (x = 0, y = 0)
```

A value gives every part, in the order the type declares them (V3). There are no
default values yet, so no part can be left out; Swift, too, takes parts in their
declared order.

Each part takes its type from the type's declaration: `x` is a `Meters`, so `0` is
read as a `Meters`. Parts nest the same way:

```bm
let line: Line = (start = (x = 0, y = 0), end = (x = 5, y = 5))
```

Throughout the language, `:` means "has type" and `=` means "has value". The
type declaration says each part's type with `:`; the value gives each part's value
with `=`, in the same parentheses. The `=` inside the parentheses is the same
relation as the `let`'s `=`: a name bound to a value, one level down. Elm writes
records the same way: `{ x : Int }` for the type, `{ x = 0 }` for the value.

## Copying with changes

Values do not change, so a changed milestone is a new milestone. `with` makes one from
another value and names only the parts that differ:

```bm
type Day: int
type Name: string
type Milestone: (name: Name, day: Day, end: Day)

entry fn moved(m: Milestone, day: Day): Milestone {
  return (m with day = day)
}

entry fn renamed(m: Milestone, day: Day): Milestone {
  return (m with day = day, name = "Beta")
}
```

Read `(m with day = 12)` as "`m`, with its `day` 12". `m` itself is as it was.

- **It means the value it stands for.** `(m with day = 12)` is
  `(name = m.name, day = 12, end = m.end)`, and is checked, proved and generated as
  that value. When changed parts are given out of declaration order in a
  function, resolution can bind their values before constructing the record
  in declaration order. The bindings preserve evaluation at the copy's site.
  Adding a part to the type changes no existing copy.
- **Commas separate the parts.** Changed parts can come in any order. Each name
  must be declared by the type and appear at most once. The copy keeps the
  original value for every omitted part, and at least one part must be omitted.
  The changed values follow the same evaluation order as other expressions.
- **The parentheses are always written**, as around any value with parts.
- **What is copied is a name, or a part of one**: `m` or `task.dates`. Name the result
  of a call first.
- **The type stays the same.** A copy of a `Milestone` is a `Milestone`, even where
  another type has the same parts.
- **Copies nest**: `(m with dates = (m.dates with end = 5))`.

A type with choices has no copy: which parts it has depends on its choice, so give the
choice again, `blocked(on = 3)`. A platform's `in` type has none either, since only the
platform makes its values.

It is a keyword, not a function of the type, because a call gives values by position and
a copy gives them by name. C# and F# write it the same way, `m with { Day = 12 }`.

## Why the type is written

The type is always in the declaration, once. A single-value type and a type with
parts are written the same way, and every value's type can be read from its line
without looking anywhere else. Swift and Zig also give a literal its type from its
context.

## In Lean

Values are part of `Valid`, in
[`lean/Buttermilk/Valid.lean`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/Buttermilk/Valid.lean),
where `Fits` states V3 and V5 for a value at any depth. The checker's
`check_eq_nil_iff`, shown on [Types](./types#in-lean), covers V1–V6 with T1–T11:
it accepts exactly the valid files.

## Not decided yet

- Whether a later version of the language adds values that can change, and how
  they are marked.
- Values declared anywhere other than the top level of a file, once there are
  functions to declare them in.
