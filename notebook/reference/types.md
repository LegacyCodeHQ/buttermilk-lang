# Types

**Status:** Proposed

A type declaration names a new type and the primitive it is stored as:

```
type Celsius: i32
```

Read it as "a `Celsius` is stored as an `i32`". The type is new: a `Celsius` is
not an `i32`, and it is not any other type stored as an `i32`.
[Primitives and representations](../concepts/primitives-and-representations)
gives the meaning.

## Syntax

```
type Name: primitive
```

| Part        | Is                                                          |
| ----------- | ----------------------------------------------------------- |
| `type`      | The keyword that starts a type declaration                  |
| `Name`      | The new type's name                                         |
| `:`         | "Stored as"                                                 |
| `primitive` | One of the [primitives](#primitives): `u8` to `u64`, `i8` to `i64`, `f32`, `f64` |

### Why `:` and not `=`

In Rust and TypeScript, `type X = Y` declares an alias: `X` is another name for
`Y`, and the two mix freely. A Buttermilk type is the opposite, so it is not
written with `=`. The colon follows Rust's and Swift's `enum E: u8`, where it
says how the values are stored.

## Primitives

| Primitive                 | Page                                                         |
| ------------------------- | ------------------------------------------------------------ |
| `u8`, `u16`, `u32`, `u64` | [Unsigned integers](../primitives/unsigned-integers)         |
| `i8`, `i16`, `i32`, `i64` | [Signed integers](../primitives/signed-integers)             |
| `f32`, `f64`              | [Floating-point numbers](../primitives/floating-point-numbers) |

## Rules

| ID  | Rule                                                              | Why                                                                                       | Write instead                                   |
| --- | ----------------------------------------------------------------- | ----------------------------------------------------------------------------------------- | ----------------------------------------------- |
| T1  | The representation must be a primitive                            | A type is stored as something the machine holds directly                                  | `type Celsius: i32`, not `type Celsius: Kelvin` |
| T2  | A primitive appears only as the representation in a type declaration | A program works with named types; a primitive says only how one is stored             | Declare a type, `type Port: u16`, and use `Port` |

## Deferred

- How a type declares its operations and equality.
- Rules for names: their spelling and uniqueness.
- Types stored as more than one value, and types over only some of a primitive's
  values.
