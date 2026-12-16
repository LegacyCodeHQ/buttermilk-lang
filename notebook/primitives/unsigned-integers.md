# Unsigned integers

**Status:** Replaced by [Integers](./integers)

This page records an earlier direction. Buttermilk's integers now follow Java's,
starting with `int`; see [Integers](./integers).

`u8`, `u16`, `u32` and `u64` hold whole numbers from $0$ to $2^N - 1$, where $N$ is
the width in bits. They are representations of named types, as
[Primitives and representations](../concepts/primitives-and-representations)
explains. This page decides what happens when an operation on them goes wrong.

Each failure is discussed for `u8` first, the smallest, with values $0$ to $255$.
A decision for `u8` holds for every unsigned width unless the page says otherwise.

## What can go wrong

| #   | Failure                 | Example                             | Status  |
| --- | ----------------------- | ----------------------------------- | ------- |
| 1   | Addition overflow       | `255 + 1`                           | Decided |
| 2   | Subtraction underflow   | `0 - 1`                             | Decided |
| 3   | Multiplication overflow | `16 * 16`                           | Decided |
| 4   | Division by zero        | `x / 0`, `x % 0`                    | Decided |
| 5   | Shift too far           | `x << 8`                            | Decided |
| 6   | Narrowing conversion    | `300`, `-1`, `3.7` or NaN to a `u8` | Decided |
| 7   | Literal out of range    | `let x: u8 = 256`                   | Decided |

Every failure is handled as Rust handles it. Rust does not handle them all
alike: some wrap in a release build, one always stops the program, and one is
refused when compiling. Each section below says which.

## 1. Addition overflow

The same expression, `255 + 1` on a `u8`, gives different answers elsewhere:

| Language | Result                                                                 |
| -------- | ---------------------------------------------------------------------- |
| C        | `0`, silently: widened to `int`, summed to `256`, cut back when stored |
| Java     | No unsigned byte; `byte` is $-128$ to $127$                            |
| Go       | `0`, silently                                                          |
| Rust     | A crash in debug builds, `0` in release builds                         |
| Swift    | A crash                                                                |
| Zig      | A crash in safe builds, undefined in fast builds                       |

**Decided:** Buttermilk does what Rust does. In a debug build, overflow stops the
program with an error. In a release build, the sum wraps:
$255 \oplus_{u8} 1 = 0$. The answer is never undefined.

## 2. Subtraction underflow

`0 - 1` on a `u8` has no answer among $0$ to $255$. Languages treat it as they
treat addition overflow, and Rust again crashes in debug builds and wraps in
release builds.

**Decided:** the same as addition. In a debug build, underflow stops the program
with an error. In a release build, the difference wraps:
$0 \ominus_{u8} 1 = 255$.

## 3. Multiplication overflow

**Decided:** the same as addition. In a debug build, overflow stops the program
with an error. In a release build, the product wraps:
$16 \otimes_{u8} 16 = 256 \bmod 256 = 0$.

## 4. Division by zero

Division and remainder by zero have no answer to wrap to.

**Decided:** as in Rust, `x / 0` and `x % 0` stop the program with an error in
every build, debug and release.

## 5. Shift too far

Shifting a `u8` by 8 or more bits moves every bit out.

**Decided:** as in Rust. In a debug build, the shift stops the program with an
error. In a release build, the shift amount is taken modulo the width, so
`x << 8` on a `u8` is `x << 0`, which is `x`.

## 6. Narrowing conversion

**Decided:** as Rust's `as` conversion, which never stops the program:

| From          | Example     | Result | Rule                                       |
| ------------- | ----------- | ------ | ------------------------------------------ |
| Wider integer | `300` → u8  | `44`   | Keeps the low 8 bits: $300 \bmod 256$      |
| Signed        | `-1` → u8   | `255`  | Keeps the bit pattern                      |
| Float         | `3.7` → u8  | `3`    | Rounds toward zero                         |
| Float         | `300.0` → u8 | `255` | Clamps to the largest value                |
| Float         | `-1.0` → u8 | `0`    | Clamps to the smallest value               |
| Float         | NaN → u8    | `0`    |                                            |

Rust also has a checked conversion, `u8::try_from(300)`, which gives an error
instead. Whether Buttermilk has both, and how each is written, is decided with
conversions.

## 7. Literal out of range

**Decided:** as in Rust, `let x: u8 = 256` is refused when compiling. A literal
must be one of the type's values.

## Deferred

- A type choosing its own overflow behaviour, such as always failing or
  clamping, comes later.
- What a debug build and a release build are is not defined yet.
