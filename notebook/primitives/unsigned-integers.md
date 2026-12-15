# Unsigned integers

**Status:** Proposed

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
| 3   | Multiplication overflow | `16 * 16`                           | Open    |
| 4   | Division by zero        | `x / 0`, `x % 0`                    | Open    |
| 5   | Shift too far           | `x << 8`                            | Open    |
| 6   | Narrowing conversion    | `300`, `-1`, `3.7` or NaN to a `u8` | Open    |
| 7   | Literal out of range    | `let x: u8 = 256`                   | Open    |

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

## Deferred

- A type choosing its own overflow behaviour, such as always failing or
  clamping, comes later.
- What a debug build and a release build are is not defined yet.
