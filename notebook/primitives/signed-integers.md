# Signed integers

**Status:** Replaced by [Integers](./integers)

This page records an earlier direction. Buttermilk's integers now follow Java's,
starting with `int`; see [Integers](./integers).

`i8`, `i16`, `i32` and `i64` hold whole numbers from $-2^{N-1}$ to $2^{N-1} - 1$, in
two's complement, where $N$ is the width in bits. They are representations of
named types, as
[Primitives and representations](../concepts/primitives-and-representations)
explains. This page decides what happens when an operation on them goes wrong.

Each failure is discussed for `i8` first, the smallest, with values $-128$ to $127$.
There is one more negative value than positive, which causes the failures
unsigned integers do not have. A decision for `i8` holds for every signed width.

## What can go wrong

| #   | Failure                 | Example                                 | Status  |
| --- | ----------------------- | --------------------------------------- | ------- |
| 1   | Addition overflow       | `127 + 1`                               | Decided |
| 2   | Subtraction overflow    | `-128 - 1`                              | Decided |
| 3   | Multiplication overflow | `64 * 2`                                | Decided |
| 4   | Division by zero        | `x / 0`, `x % 0`                        | Decided |
| 5   | Division overflow       | `-128 / -1`, `-128 % -1`                | Decided |
| 6   | Negation overflow       | `-(-128)`, the absolute value of `-128` | Decided |
| 7   | Shift too far           | `x << 8`                                | Decided |
| 8   | Narrowing conversion    | `200`, `3.7` or NaN to an `i8`          | Decided |
| 9   | Literal out of range    | `let x: i8 = 128`                       | Decided |

Every failure is handled as Rust handles it, as for
[unsigned integers](./unsigned-integers): some wrap in a release build, some
always stop the program, and one is refused when compiling.

## 1–3. Addition, subtraction and multiplication overflow

**Decided:** in a debug build, overflow stops the program with an error. In a
release build, the result wraps around the range:

| Expression | Release result |
| ---------- | -------------- |
| `127 + 1`  | `-128`         |
| `-128 - 1` | `127`          |
| `64 * 2`   | `-128`         |

## 4. Division by zero

**Decided:** `x / 0` and `x % 0` stop the program with an error in every build.

## 5. Division overflow

$-128 / -1 = 128$, which an `i8` cannot hold.

**Decided:** as in Rust, `-128 / -1` and `-128 % -1` stop the program with an
error in every build, like division by zero.

## 6. Negation overflow

$-(-128) = 128$, which an `i8` cannot hold. The absolute value of $-128$ fails the
same way.

**Decided:** in a debug build, it stops the program with an error. In a release
build, it wraps: `-(-128)` and the absolute value of `-128` are both `-128`.

## 7. Shift too far

**Decided:** as for unsigned integers. In a debug build, shifting by 8 or more
bits stops the program with an error. In a release build, the shift amount is
taken modulo the width. A right shift of a signed integer copies the sign bit,
so `-128 >> 1` is `-64`.

## 8. Narrowing conversion

**Decided:** as Rust's `as` conversion, which never stops the program:

| From          | Example        | Result | Rule                                   |
| ------------- | -------------- | ------ | -------------------------------------- |
| Wider integer | `200` → i8     | `-56`  | Keeps the low 8 bits                   |
| Float         | `3.7` → i8     | `3`    | Rounds toward zero                     |
| Float         | `-3.7` → i8    | `-3`   | Rounds toward zero                     |
| Float         | `200.0` → i8   | `127`  | Clamps to the largest value            |
| Float         | `-200.0` → i8  | `-128` | Clamps to the smallest value           |
| Float         | NaN → i8       | `0`    |                                        |

A checked conversion, which gives an error instead, is decided with conversions.

## 9. Literal out of range

**Decided:** `let x: i8 = 128` is refused when compiling. `let x: i8 = -128` is
accepted.

## Deferred

- A type choosing its own overflow behaviour comes later.
- What a debug build and a release build are is not defined yet.
