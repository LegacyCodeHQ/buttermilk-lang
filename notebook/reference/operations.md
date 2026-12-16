# Operations

**Status:** Decided

A type has no operations until it declares them. An `op` line says which
operations a type allows:

```
type Meters: u8
op Meters: +, -

let a: Meters = 3
let b: Meters = 4
let total: Meters = a + b
```

For now the operations are `+` and `-`. Equality comes later.

## Two forms

A type backed by a primitive takes the primitive's own operations, with the
short form:

```
op Meters: +, -
```

`Meters + Meters` gives a `Meters`. Overflow works as it does for the primitive,
the same as in Rust: a debug build panics, and a release build wraps
([Unsigned integers](../primitives/unsigned-integers)).

A type with parts defines each operation on its own line:

```
type Point: (x: Meters, y: Meters)
op Point: + (p, q) = (x = p.x + q.x, y = p.y + q.y)
op Point: - (p, q) = (x = p.x - q.x, y = p.y - q.y)
```

`p` and `q` are both `Point`, and the result is a `Point`. Inside the body,
`p.x + q.x` uses `Meters`' own `+`.

A type with choices can't declare operations yet. That waits for pattern
matching.

## Values from other values

A value can be more than a literal:

| Form           | Example          | Is                                    |
| -------------- | ---------------- | ------------------------------------- |
| A name         | `a`              | A declared value                      |
| A part         | `p.x`            | One part of a value with parts        |
| A sum          | `a + b`          | The type's `+`                        |
| A difference   | `a - b`          | The type's `-`                        |
| A literal      | `a + 1`          | Takes its type from context, as always |

A chain is read left to right, as in Rust: `a + b - c` is `(a + b) - c`. There
are no parentheses yet.

Each side of `+` or `-` takes its type from context: in
`let total: Meters = a + 1`, both `a` and `1` must be `Meters`.

Values can be declared in any order, so a value can refer to one declared later.

## Rules

| ID  | Rule | Why | Write instead |
| --- | ---- | --- | ------------- |
| O1  | An `op` line names a declared type | A name that no declaration gives means nothing | Declare it, `type Kelvin: u8`, or use a declared type |
| O2  | The short form is for primitive-backed types, the defined form for types with parts, and a type with choices has no operations yet | A primitive brings its own operations; parts need to be told how to combine | `op Meters: +`; `op Point: + (p, q) = …` |
| O3  | A type declares each operation at most once | An operation must say which definition it means | Remove the second `+` |
| O4  | `+` or `-` is used only on a type that declares it | Operations are opt-in | Add `op Meters: +` |
| O5  | Parameter names are lowercase camel case, differ from each other, and don't reuse a top-level value's name | A name must say which value it means; no shadowing | `op Point: + (p, q) = …`, not `(p, p)` |
| O6  | A name in a value refers to a declared value, or to a parameter inside an `op` body | A name that no declaration gives means nothing | Declare it, or use a declared name |
| O7  | A part access names a part of the value's type | A value has only its type's parts | `p.x`, not `p.z` |
| O8  | A value can't depend on itself, directly or through other values | It would have no value to start from | Break the loop |
| O9  | Each name, part and sum has the type its context expects | A value is checked against its type, and nothing else | `let total: Meters = a + b` with `a` and `b` both `Meters` |

As with types and values, the error for a repeat points at the second
occurrence. In `op Meters: +, +` that is the second `+`; with two
`op Point: +` lines it is the second line's `+`.

## Not decided yet

- Equality, and the built-in `Comparison: equal | unequal` it returns.
- Operations on types with choices, once there is pattern matching.
- Operations across types, such as `Meters / Seconds`.
- Parentheses in values.
- Operations other than `+` and `-`.
