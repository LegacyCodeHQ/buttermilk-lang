# Signed integers

**Status:** Proposed

`i8`, `i16`, `i32` and `i64` hold whole numbers from $-2^{N-1}$ to $2^{N-1} - 1$, in
two's complement, where $N$ is the width in bits. They are representations of
named types, as
[Primitives and representations](../concepts/primitives-and-representations)
explains. This page decides what happens when an operation on them goes wrong.

Each failure is discussed for `i8` first, the smallest, with values $-128$ to $127$.
There is one more negative value than positive, which causes the failures
unsigned integers do not have.

## What can go wrong

| #   | Failure                 | Example                               | Status |
| --- | ----------------------- | ------------------------------------- | ------ |
| 1   | Addition overflow       | `127 + 1`                             | Open   |
| 2   | Subtraction overflow    | `-128 - 1`                            | Open   |
| 3   | Multiplication overflow | `64 * 2`                              | Open   |
| 4   | Division by zero        | `x / 0`, `x % 0`                      | Open   |
| 5   | Division overflow       | `-128 / -1`, `-128 % -1`              | Open   |
| 6   | Negation overflow       | `-(-128)`, the absolute value of `-128` | Open |
| 7   | Shift too far           | `x << 8`                              | Open   |
| 8   | Narrowing conversion    | `200`, `3.7` or NaN to an `i8`        | Open   |
| 9   | Literal out of range    | `let x: i8 = 128`                     | Open   |
