# Primitives and representations

**Status:** Decided

A primitive is a value the machine works with directly: an 8-bit unsigned
integer, a 64-bit float. In Buttermilk a primitive is never a type a program
uses. It is only the _representation_ of a named type: how that type's values
are stored.

| In mathematics                                          | In programming                              |
| ------------------------------------------------------- | ------------------------------------------- |
| A finite set of values, $\mathit{i32}$                  | A primitive, `i32`                          |
| A new set $\mathit{Celsius}$ in bijection with it       | `type Celsius: i32`                        |
| The bijection $\mathit{wrap} : \mathit{i32} \to \mathit{Celsius}$ | Making a `Celsius` from its representation |
| Its inverse, $\mathit{unwrap}$                          | Reading the representation, inside the type only |
| $\mathit{Celsius} \neq \mathit{Fahrenheit}$, though both are copies of $\mathit{i32}$ | Two named types never mix |

## The primitives

Each primitive is a finite set of bit patterns, read as numbers.

| Primitive                   | Its values                                          | Count    |
| --------------------------- | --------------------------------------------------- | -------- |
| `u8`, `u16`, `u32`, `u64`   | $\{0, 1, \ldots, 2^N - 1\}$                         | $2^N$    |
| `i8`, `i16`, `i32`, `i64`   | $\{-2^{N-1}, \ldots, 2^{N-1} - 1\}$, two's complement | $2^N$  |
| `f32`, `f64`                | IEEE 754 binary floats, with $\pm\infty$, $-0$ and NaN | finite |

Here $N$ is the width in bits.

**Deferred:** `u128` and `i128`, pointer-sized integers, pointers, bytes, text and
characters. Each comes with the slice that needs it. There is no Boolean
primitive; that is a separate decision.

## What the machine's arithmetic means

A primitive's operations are not the arithmetic of whole or real numbers.

**Integers wrap.** Adding two `u8` values on the machine gives the sum modulo
$2^8$:

$$
200 + 100 = 300 \quad\text{but}\quad 200 \oplus_{u8} 100 = 300 \bmod 256 = 44
$$

So $\oplus_{u8}$ is addition in $\mathbb{Z}/2^8\mathbb{Z}$, not in $\mathbb{Z}$.
What Buttermilk does when that happens is decided one failure at a time, in
[What can go wrong](#what-can-go-wrong).

**Floats round.** Each float operation gives the exact result rounded to the
nearest float:

$$
x \oplus y = \mathit{round}(x + y)
$$

That makes float addition not associative, and NaN not equal to itself:

$$
(0.1 \oplus 0.2) \oplus 0.3 \neq 0.1 \oplus (0.2 \oplus 0.3), \qquad \mathit{NaN} \neq \mathit{NaN}
$$

So even equality is a choice a float-based type has to make.

## What can go wrong

Each family of primitives fails in its own ways, and each failure is decided on
its own page:

- [Unsigned integers](../primitives/unsigned-integers)
- [Signed integers](../primitives/signed-integers)
- [Floating-point numbers](../primitives/floating-point-numbers)

## A named type over a representation

::: info Definition
A declaration `type T: R` introduces a new set $T$ and a bijection

$$
\mathit{wrap}_T : R \to T, \qquad \mathit{unwrap}_T : T \to R
$$

with $\mathit{unwrap}_T(\mathit{wrap}_T(r)) = r$ and
$\mathit{wrap}_T(\mathit{unwrap}_T(t)) = t$.
:::

Three things follow.

1. **Same values, same size.** $T$ has exactly as many values as $R$, stored the
   same way. At runtime $\mathit{wrap}$ and $\mathit{unwrap}$ do nothing, so a
   named type costs nothing.
2. **Nominal, not structural.** `type Celsius: i32` and `type Fahrenheit: i32`
   are two different sets. Having the same representation does not make them
   the same type.
3. **Nothing is inherited.** The declaration gives only the bijection. A
   `Celsius` has no `+`, no `<` and no equality until the type declares them.
   $\mathit{unwrap}$ is visible only inside the type's own definition, so code
   elsewhere cannot reach the `i32` and use its operations.

   Equality too is asked for, never given: a type derives it from its
   representation, as Rust's `#[derive(PartialEq, Eq)]` and Haskell's
   `deriving (Eq)` do. A float-based type that derives equality must say what
   it does with NaN.

The third point is _representation independence_: code outside a type cannot
observe how it is stored. Changing `Celsius` from `i32` to `i64` changes no
caller that compiled before, as long as the type keeps the same operations.

**Deferred:** a type over only some of its representation's values, such as a
`Celsius` that refuses values below absolute zero. That is a subset of $R$, not
a bijection with it, and comes in a later slice.

## In type theory

`type Celsius: i32` is three ideas at once: a **generative, abstract newtype,
isomorphic to its representation**.

### Generative: nominal typing

Each declaration creates a fresh type, distinct from every other, even one with
an identical definition. ML calls this _generativity_. It is why
$\mathit{Celsius} \neq \mathit{Fahrenheit}$ although both are stored as `i32`.

The opposite is _structural_ typing, as in TypeScript, where two types with the
same shape are the same type. Buttermilk is nominal.

### Isomorphic: a newtype

$\mathit{wrap}_T$ and $\mathit{unwrap}_T$ undo each other, so

$$
T \cong R
$$

$T$ and $R$ have the same values, one for one. Formally, $T$ is an inductive type
with one constructor and one field, often called a _newtype_, after Haskell's
keyword for it.

### Abstract: an existential type

Because $\mathit{unwrap}_T$ is visible only inside the type's own definition,
code elsewhere sees the type and its operations but not its representation.
Mitchell and Plotkin showed that such an abstract type is an _existential type_:

$$
\exists R.\; \{\text{the type's operations, written over } R\}
$$

"There is some representation $R$, and you cannot know which."

Reynolds's _abstraction theorem_, a consequence of parametricity, is what makes
representation independence hold: since no outside code can depend on which $R$
it is, changing `i32` to `i64` cannot change what any caller computes, as long as
the operations agree.

### References

- Mitchell and Plotkin, _Abstract types have existential type_, 1988.
- Reynolds, _Types, abstraction and parametric polymorphism_, 1983.

## In Lean

So far the specification has one primitive, `int`, a 32-bit signed integer as
Java's ([Integers](../primitives/integers)), in
[`lean/Buttermilk/Primitive.lean`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/Buttermilk/Primitive.lean):

<<< lean:lean/Buttermilk/Primitive.lean#primitive

A type declaration keeps its name and representation as written, with where each
starts, so that the checker can refuse one and say where
([Types](../reference/types#in-lean) has the rules and the proof):

<<< lean:lean/Buttermilk/Type.lean#type-decl

**Not yet in Lean:**

- The other primitives, each added after `int`.
- Each primitive's set of values, using Lean's own `UInt8`–`UInt64`,
  `Int8`–`Int64`, `Float32` and `Float`.
- Each declared type as a one-field structure, such as
  `structure Celsius where val : UInt8`, the newtype above.
- A theorem that two declarations with different names are different types,
  even with the same representation.

## Notation

| Written                 | Means                                             |
| ----------------------- | ------------------------------------------------- |
| $\mathit{i32}$          | The set of values of the primitive `i32`          |
| $T \cong R$             | $T$ and $R$ are in bijection                      |
| $\exists R.\; \ldots$ | An abstract type: some representation $R$, unknown outside the type |
| $\mathit{wrap}_T$, $\mathit{unwrap}_T$ | The bijection a declaration introduces |
| $\oplus_{R}$            | The machine's addition on primitive $R$           |
| $\mathbb{Z}/2^N\mathbb{Z}$ | The integers modulo $2^N$                      |
