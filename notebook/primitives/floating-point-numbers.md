# Floating-point numbers

**Status:** Decided for storage and decimal literals. Arithmetic, comparisons,
conversions and numeric contracts are deferred.

## Storing a double

A named type stored as `double` carries an IEEE 754 binary64 value. A decimal
literal has digits on both sides of a point and an optional leading minus.
The reader rounds once to nearest, breaking ties to even. Overflow is a
[V5](../reference/values) error. The sign of zero survives a round trip.
Integer literals stay with integer types. Exponent notation is deferred.

Platform answers match either sign of zero, including inside a record or list.
The IR and conformance records preserve the exact 64 bits. A platform may
choose its own text for display. Two adjacent values must stay distinct even
when a display rounds them to the same text.

```bm
type Temperature: double
```

## Further operations (proposed)

`float` and `double` are IEEE 754 binary floats: a finite set of numbers, together with
$+\infty$, $-\infty$, $-0$ and NaN ("not a number"). They are representations of
named types, as
[Primitives and representations](../concepts/primitives-and-representations)
explains. This page decides what happens when an operation on them goes wrong.

Floats do not fail the way integers do. An operation always gives a float; the
trouble is that the float may be NaN, an infinity, or a rounded answer.

## What can go wrong

| #   | Failure                    | Example                                         | Status  |
| --- | -------------------------- | ----------------------------------------------- | ------- |
| 1   | NaN produced               | `0.0 / 0.0`, `∞ - ∞`, `sqrt(-1.0)`              | Decided |
| 2   | Infinity produced          | `1.0 / 0.0`, a result too large to hold         | Decided |
| 3   | NaN is not equal to itself | `NaN == NaN` is false                           | Decided |
| 4   | NaN has no order           | `NaN < 1.0` and `NaN >= 1.0` are both false     | Decided |
| 5   | Two zeros                  | `-0.0 == 0.0`, but `1.0 / -0.0` is `-∞`         | Decided |
| 6   | Rounding                   | `0.1 + 0.2` is not `0.3`                        | Decided |
| 7   | Conversion to an integer   | `3.7`, `1e10` or NaN to an `i32`                | Decided |
| 8   | Conversion from an integer | a `u64` above $2^{53}$ to a `double` loses digits | Decided |
| 9   | Literal not exact          | `0.1` has no exact binary float                 | Decided |

Every failure is handled as Rust handles it, which is as IEEE 754 says: no float
operation stops the program, in any build.

## 1–2. NaN and infinity produced

**Decided:** operations give NaN or an infinity, as IEEE 754 says, without an
error. `0.0 / 0.0` is NaN, `1.0 / 0.0` is $+\infty$, and a NaN carries through
every operation that uses it.

## 3. NaN is not equal to itself

**Decided:** `==` follows IEEE 754, so `NaN == NaN` is false. Because equality is
then not reflexive, a float is not a full equality in the mathematical sense, as
Rust's `f64` has `PartialEq` but not `Eq`. A type over a float that derives
equality must say what it does with NaN, as
[Primitives and representations](../concepts/primitives-and-representations)
records.

## 4. NaN has no order

**Decided:** `<`, `<=`, `>` and `>=` follow IEEE 754: each is false when either side
is NaN. Floats are only partially ordered, as Rust's `PartialOrd`. A total order,
for sorting, is a separate operation, like Rust's `total_cmp`, which puts every
value, NaN included, in one fixed order.

## 5. Two zeros

**Decided:** `-0.0 == 0.0` is true, and the sign stays visible where IEEE 754
shows it: `1.0 / -0.0` is $-\infty$.

## 6. Rounding

**Decided:** each operation rounds its exact result to the nearest float, with
ties to the even one, without an error. `0.1 + 0.2` is
`0.30000000000000004`.

## 7. Conversion to an integer

**Decided:** as Rust's `as` conversion, which never stops the program. It rounds
toward zero and clamps to the integer's range:

| Example         | Result         |
| --------------- | -------------- |
| `3.7` → i32     | `3`            |
| `-3.7` → i32    | `-3`           |
| `1e10` → i32    | `2147483647`   |
| `-1e10` → i32   | `-2147483648`  |
| NaN → i32       | `0`            |

## 8. Conversion from an integer

**Decided:** as Rust's `as` conversion, the integer is rounded to the nearest
float without an error. An `f64` holds every integer up to $2^{53}$ exactly;
$2^{53} + 1$ becomes $2^{53}$.

## 9. Literal not exact

**Decided:** a literal is rounded to the nearest float, so `0.1` is accepted and
stored as the float closest to it. A literal too large for the type, such as
`1e400` for a `double`, is refused when compiling.

## Deferred

- A type that refuses NaN or infinities, such as `Meters`, comes with named types
  that take only some of their representation's values.
- A checked conversion, which gives an error instead, is decided with
  conversions.
