# Floating-point numbers

**Status:** Proposed

`f32` and `f64` are IEEE 754 binary floats: a finite set of numbers, together with
$+\infty$, $-\infty$, $-0$ and NaN ("not a number"). They are representations of
named types, as
[Primitives and representations](../concepts/primitives-and-representations)
explains. This page decides what happens when an operation on them goes wrong.

Floats do not fail the way integers do. An operation always gives a float; the
trouble is that the float may be NaN, an infinity, or a rounded answer.

## What can go wrong

| #   | Failure                    | Example                                  | Status |
| --- | -------------------------- | ---------------------------------------- | ------ |
| 1   | NaN produced               | `0.0 / 0.0`, `∞ - ∞`, `sqrt(-1.0)`       | Open   |
| 2   | Infinity produced          | `1.0 / 0.0`, a result too large to hold  | Open   |
| 3   | NaN is not equal to itself | `NaN == NaN` is false                    | Open   |
| 4   | NaN has no order           | `NaN < 1.0` and `NaN >= 1.0` are both false | Open |
| 5   | Two zeros                  | `-0.0 == 0.0`, but `1.0 / -0.0` is `-∞`  | Open   |
| 6   | Rounding                   | `0.1 + 0.2` is not `0.3`                 | Open   |
| 7   | Conversion to an integer   | `3.7`, `1e10` or NaN to an `i32`         | Open   |
| 8   | Conversion from an integer | a `u64` above $2^{53}$ to an `f64` loses digits | Open |
| 9   | Literal not exact          | `0.1` has no exact binary float          | Open   |
