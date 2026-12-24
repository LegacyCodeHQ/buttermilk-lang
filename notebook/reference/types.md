# Types

**Status:** Decided

A type declaration names a new type and the primitive it is stored as:

```bm
type Celsius: i32
```

Read it as "a `Celsius` is stored as an `i32`". The type is new: a `Celsius` is
not an `i32`, and it is not any other type stored as an `i32`.
[Primitives and representations](../concepts/primitives-and-representations)
gives the meaning.

## Syntax

```bm
type Name: primitive
```

| Part        | Is                                                          |
| ----------- | ----------------------------------------------------------- |
| `type`      | The keyword that starts a type declaration                  |
| `Name`      | The new type's name, following [T3](#type-names)            |
| `:`         | "Stored as"                                                 |
| `primitive` | One of the [primitives](#primitives): `int`, `long`, `double` or `string` |

### Why `:` and not `=`

In Rust and TypeScript, `type X = Y` declares an alias: `X` is another name for
`Y`, and the two mix freely. A Buttermilk type is the opposite, so it is not
written with `=`. The colon follows Rust's and Swift's `enum E: u8`, where it
says how the values are stored.

## Types with several parts

A type may be stored as several named parts, in parentheses:

```bm
type Meters: int
type Point: (x: Meters, y: Meters)
```

Read it as "a `Point` is stored as an `x`, which is a `Meters`, and a `y`, which is a
`Meters`". Each part is a declared type, never a primitive (T2), so a
`Celsius` cannot be put where a `Meters` belongs. The colon after the name means "stored as", as in `type Celsius: int`,
and each part's colon means "has type". A long declaration may wrap:

```bm
type Line: (start: Point, end: Point)
```

A type declares only what its values are made of. Functions that work on them are
declared outside it ([Paradigm](../#paradigm)).

## Types with choices

A type may instead be one of several choices, separated by `|`, read as "or". Each
choice has a tag, and may have parts:

```bm
type Visibility: public | private
type Shape: circle(radius: Meters) | square(side: Meters)
```

A type with choices has at least two (T11). One word after `:` is always a
primitive, so `type Celsius: u9` is a misspelled primitive (T1), never a type with
the single choice `u9`.

A value names one tag, and gives its parts with `=`, as any value does:

```bm
let v: Visibility = public
let s: Shape = circle(radius = 5)
```

This is a sum type, or tagged union, as in Elm, Haskell, OCaml and TypeScript,
which also separate choices with `|`.

### Tags tell choices apart

Two choices may have the same parts; their tags tell them apart, never their
shape:

```bm
type Edge: width(size: Meters) | height(size: Meters)

let a: Edge = width(size = 3)
let b: Edge = height(size = 3)
```

Two types may use the same tag. A value's type comes from its annotation, so the
annotation says whose tag it is, and nothing needs to be written to say so, as
Rust's `Light::On` does:

```bm
type Light: on | off
type Switch: on | off

let l: Light = on
let s: Switch = on
```

### Tag names

A tag starts lowercase, with or without parts, and is spelled like a value or part
name, camel case included: `circle`, `public`, `notStarted`. A tag is a choice, not
a type, so it never starts uppercase. Swift spells its cases the same way.

### Recursive types

A type may contain itself, directly or through other types, as long as some value
of it can be written: a choice must end the chain.

```bm
type Path: step(distance: Meters, rest: Path) | end
type Node: (next: Node)
type Loop: left(next: Loop) | right(next: Loop)
```

| Type   | Is                                   |
| ------ | ------------------------------------ |
| `Path` | Allowed: `end` ends it               |
| `Node` | Refused: no value can be written     |
| `Loop` | Refused: every choice needs a `Loop` |

```bm
let walk: Path = step(distance = 3, rest = step(distance = 4, rest = end))
```

The one rule, T9, is that every type has at least one value that can be written. In
type theory such a type is _inhabited_. Rust refuses `struct Node { next: Node }`
for the same reason: it would have infinite size.

## A range of values

A type stored as `int` or `long` can hold only some of its primitive's
values. `in` and a half-open range follow the primitive: the first endpoint
is a value of the type, and the last is the first value after them.

```bm
type Minute: int in 0..<60
type Offset: long in -10..<10
```

A minute is 0 to 59 wherever it appears. The range belongs to the type, not
to one use of it, so a platform type with a `Minute` part holds a minute in
range too. It is optional: a type without one holds every value of its
primitive.

- **A literal** of the type is inside the range: `let m: Minute = 60` is V5.
- **No `+` or `-`**: either could leave the range, so a type with a range
  declares neither (O2). It may declare the comparisons `<`, `<=`, `>` and
  `>=`. To compute with one, a function unwraps it and converts the result
  back, which the verifier proves stays in range
  ([Conversions](./conversions)).
- **In the IR**, the type carries `"limits": {"from": "0", "until": "60"}`,
  each endpoint as decimal text, so a generator can check a value that the
  platform hands in.

A `range<T>` value is a different thing: two endpoints that a program
stores or walks over. A type's range limits every value of the type.

The generated code checks the range where the platform hands a value in
([Checking a range at the boundary](../targets/#checking-a-range-at-the-boundary)).
So the language can rely on it: reading a name or a part at a type with a
range gives a value in the range, in Lean's semantics as in each target.
The verifier uses that fact
([Verification](./verification#a-value-of-a-type-with-a-range)).

## Order

Top-level declarations may come in any order: a type may be used above the line
that declares it, as in Rust, Go and Elm.

```bm
let room: Celsius = 25

type Celsius: int
```

## Type names

A type name starts with an uppercase ASCII letter and continues with ASCII
letters and digits only:

```
TypeName = Upper { Upper | Lower | Digit }
Upper    = A–Z
Lower    = a–z
Digit    = 0–9
```

| Valid        | Invalid     | Why invalid          |
| ------------ | ----------- | -------------------- |
| `Celsius`    | `celsius`   | Starts lowercase     |
| `HTTPServer` | `8Bit`      | Starts with a digit  |
| `Utf8`       | `Celsius_C` | Has an underscore    |
| `C`          | `Celsius-C` | Has a hyphen         |
| `U8`         | `Célsius`   | `é` is not ASCII     |

Keywords and primitives are lowercase, so no type name can be one.

ASCII only keeps two names that look the same from being different types, such
as one spelled with a Latin `C` and one with a Cyrillic `С`.

The parser reads any run of characters other than whitespace and the punctuation
`:` `,` `(` `)` `|` `=` as one name, so that a name such as `Célsius` or
`Celsius_C` is refused by T3 with its reason rather than as unreadable text.

### Keywords

`type`, `let`, `op`, `fn`, `needs`, `return`, `entry`, `platform`, `in`, `out`, `test`,
`returns`, `requires`, `ensures` and `unwraps` are keywords. No name may be one (P11).
Only [a postcondition](./verification) gives `result` its special meaning.

## Primitives

| Primitive                 | Page                                                           | In Lean |
| ------------------------- | -------------------------------------------------------------- | ------- |
| `int`                     | [Integers](../primitives/integers)                             | Done    |
| `long` | [Integers](../primitives/integers) | Done |
| `string` | [Strings](../primitives/strings) | Done |
| `double` | [Floating-point numbers](../primitives/floating-point-numbers) | Storage and decimal literals |

The Lean specification starts with `int` alone, and adds each other primitive
after it. `int` replaced `u8`: Buttermilk's integers follow Java's.

## Rules

| ID  | Rule                                                              | Why                                                                                       | Write instead                                   |
| --- | ----------------------------------------------------------------- | ----------------------------------------------------------------------------------------- | ----------------------------------------------- |
| T1  | The representation must be a primitive                            | A type is stored as something the machine holds directly                                  | `type Celsius: i32`, not `type Celsius: Kelvin` |
| T2  | A primitive appears only as the whole representation of a single-value type, never as a part | A program works with named types; a primitive says only how one is stored. A part typed `int` would take any `int` at all: a temperature, a port or a count | Declare a type, `type Meters: int`, and write `x: Meters`, not `x: int` |
| T3  | A type name starts with an uppercase ASCII letter, then has only ASCII letters and digits | Types read apart from values and primitives, and look-alike letters cannot make two types | `type Celsius: i32`, not `type celsius: i32` or `type Célsius: i32` |
| T4  | No two types have the same name                                   | A name must say which type it means                                                       | A different name, or remove the repeat          |
| T5  | No two parts of a type have the same name                         | A part's name must say which part it means, in the type and in every value                | `(x: Meters, y: Meters)`, not `(x: Meters, x: Meters)` |
| T6  | A part name starts with a lowercase ASCII letter, then has only ASCII letters and digits | Parts and values read apart from types, whose names start uppercase | `(start: Point)` or `(startPoint: Point)`, not `(Start: Point)` or `(start_point: Point)` |
| T7  | A tag starts with a lowercase ASCII letter, then has only ASCII letters and digits | A tag is a choice, not a type, and reads apart from types | `circle \| square`, not `Circle \| Square` |
| T8  | No two choices of a type have the same tag | A tag must say which choice it means | `on \| off`, not `on \| on` |
| T9  | Every type has at least one value that can be written | A type with no value can never be used; a recursive type needs a choice that ends it | `step(…, rest: Path) \| end`, not `(next: Node)` |
| T10 | A part's type must be declared in the file | A name that no declaration gives means nothing | Declare it, `type Kelvin: int`, or use a declared type |
| T11 | A type with choices has at least two | One word after `:` is always a primitive, so a misspelled primitive is never read as a choice | `type Switch: on \| off`, not `type Switch: on` |
| T12 | A range is on a type stored as `int` or `long`, its endpoints are integers, the first below the last, and every value in it fits the primitive | Every value the range admits must be one the type can store, and an empty range admits none | `type Minute: int in 0..<60`, not `type Minute: string in 0..<60` or `in 60..<0` |

### Same names

Names are compared exactly, so they are case-sensitive: `Celsius` and `CELSIUS`
are two different names.

The first declaration of a name is the type. Each later declaration with that name
gets T4, at its name, pointing back to the first:

```bm
type Celsius: int
type Kelvin: int
type Celsius: int
type Celsius: int
```

| Line | Gets                         |
| ---- | ---------------------------- |
| 1    | No error                     |
| 2    | No error                     |
| 3    | T4: already declared at 1:6  |
| 4    | T4: already declared at 1:6  |

```
error[T4]: `Celsius` is already declared at 1:6
  at 3:6
  found: `Celsius`
  write: a different name, or remove this declaration
```

As in Rust, Go and TypeScript, a repeat is an error even when it is identical to
the first.

### The order of errors

Declarations are reported in the order they are written. Within one declaration,
an unknown representation comes first, then a badly formed name, then a name
already used:

```bm
type celsius: int
type celsius: Kelvin
```

gives one error for the first line, and three for the second, in this order:

```
error[T1]: a type must be stored as a primitive
  at 2:15
  found: `Kelvin`
  write: int

error[T3]: a type name must start with an uppercase letter
  at 2:6
  found: `c` in `celsius`
  write: a name starting with A–Z

error[T4]: `celsius` is already declared at 1:6
  at 2:6
  found: `celsius`
  write: a different name, or remove this declaration
```

## In Lean

The rules are stated on their own as `Valid`, in
[`lean/Buttermilk/Valid.lean`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/Buttermilk/Valid.lean),
apart from how the checker computes errors:

<<< lean:lean/Buttermilk/Valid.lean#valid

The checker, in
[`lean/Buttermilk/Check.lean`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/Buttermilk/Check.lean),
reports declarations in the order they are written, and within one declaration
T1, then T3, then T4, as [The order of errors](#the-order-of-errors) shows.
Lean proves it accepts exactly the valid files, for every file, not only the
tested ones:

<<< lean:lean/Buttermilk/Check.lean#check-eq-nil-iff

Writing `Valid` before the proof found that the checker accepted an empty name,
which T3 refuses.

What is proved is the checker's answer: whether a file is accepted. The parser,
positions and the wording of errors are tested, not proved.

## Deferred

- How a type declares its operations and equality.
