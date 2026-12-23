# Integers

**Status:** Decided

Buttermilk uses Java's signed integer widths. An `int` has a 32-bit range and
a `long` has a 64-bit range. Each primitive stores a declared type.

| Buttermilk | Java  | Size   | Range                              |
| ---------- | ----- | ------ | ---------------------------------- |
| `int` | `int` | 32-bit | −2,147,483,648 to 2,147,483,647 |
| `long` | `long` | 64-bit | −9,223,372,036,854,775,808 to 9,223,372,036,854,775,807 |

There are no unsigned integers: like Java, Buttermilk has none.

## Literals

A number literal is digits, with `-` before it for a negative one, as in Java:

```bm
type Meters: int
op Meters: -

let below: Meters = -40
let back: Meters = below - -2
```

A literal must fit the integer representation of its declared type (V5).
Both representations use the same literal syntax. A `-` directly before a number, where a value
starts, makes it negative; anywhere else, `-` subtracts. `- a` is not a value:
there is no negation of a name yet.

## In each target

| Buttermilk | TypeScript | Go | Java | Rust | Swift | Dart |
| ---------- | ---------- | -- | ---- | ---- | ----- | ---- |
| `int` | `number` | `int32` | `int` | `i32`, wrapping | `Int32`, wrapping | `int`, wrapping at 32 bits |
| `long` | `bigint` | `int64` | `long` | `i64`, wrapping | `Int64`, wrapping | `int`, wrapping |

The IR writes a `long` literal as decimal text so JSON consumers preserve the
whole value. TypeScript callers use a `bigint`, such as `100n`.

## `ExitCode`

`ExitCode` is no longer built in: a program declares its own, an `out` platform
type stored as `int`, usually `platform Process { out type ExitCode: int }`
([`main`](../reference/effects#main)). `main` returns any value of it: a number, a
value of it, or one of `main`'s own. There is no rule of its own for exit codes
(M13 is gone): the operating system keeps the lowest 8 bits, so `return 256` exits
with 0 on Linux and macOS, and what range it keeps is the implementing
application's.

## Long addition

A type stored as `long` opts into `+` with a short `op` declaration. The operands
and result use that named type. Addition wraps at the signed 64-bit boundary,
as Java's `long` does. The verifier requires each addition used in a proof to
stay within the range, so a checked deadline computes the exact mathematical sum.


## Overflow

An `int` addition has a portable result when the mathematical sum fits in
the signed 32-bit range. Outside that range the target owns the result.
For example, `2147483647 + 1` wraps to `-2147483648` in Go, Java, Rust, Swift and Dart.
TypeScript and the Lean reference give `2147483648`.

An application can leave overflow to its target. If it needs a portable
result, an ordinary precondition can establish that the sum fits:

```bm
type Counter: int
op Counter: +

fn increment(count: Counter): Counter
  requires count <= 2147483646
{
  return count + 1
}
```

The caller must establish the precondition. An application can also check
the limit with `if` and choose its own outcome, such as reporting that the
counter is full. A proof that relies on a portable addition must establish
that its sum fits in range.
