# Conversions

**Status:** Decided. Built so far is listed at the end.

## The problem

A named type keeps its values apart from every other type's, and a range keeps
them inside the range. Both rules stop arithmetic that needs more than one type.
Where a minute's slot starts is a formula:

```text
slot start = minute / slot length * slot length
```

`Minute` is a position in the hour and a slot length is a span of time, so
they are two types. A type with a range grants no arithmetic (O2), and an
operation takes two values of one type (O9). Written today, `slotStart` lists
every slot by hand, and a contract checks the list against the formula
([Contracts as expressions](./verification#contracts-as-expressions)).

## Unwrapping in a function

A function may say which types it unwraps. Inside a conversion it works with
their stored numbers, and the conversion puts the result back into a named
type:

```bm
type Minute: int in 0..<60
type SlotLength: int in 10..<61
type PushesPerHour: four | six

fn slotLength(pushesPerHour: PushesPerHour): SlotLength {
  return match pushesPerHour {
    four => 15
    six => 10
  }
}

fn slotStart(pushesPerHour: PushesPerHour, minute: Minute): Minute
  unwraps Minute, SlotLength
  ensures result <= minute
{
  let length: SlotLength = slotLength(pushesPerHour)
  return Minute(minute / length * length)
}

entry fn run(pushesPerHour: PushesPerHour, minute: Minute): Minute {
  return slotStart(pushesPerHour, minute)
}
```

- **`unwraps` comes first among a function's clauses**, on its own line, before
  `requires` and `ensures`. It names the types the function sees inside, each
  stored as `int` or `long`. A reader learns from the signature where a function
  steps outside the type rules, as `needs` shows where it reaches the platform.
- **A conversion** is a type's name and one value in parentheses:
  `Minute(minute / length * length)`. Its value is a number of the type's
  primitive, `int` or `long`, and the conversion gives it the type.
- **Inside a conversion**, a name, a part or a call of a function whose type
  the function unwraps is its stored number, and `+`, `-`, `*` and `/` apply
  with no `op` line, grouped with parentheses where needed. A number literal is a number of the primitive. A conversion inside
  another gives its type back, so it is unwrapped again if the function unwraps
  that type.
- **Nothing else is allowed inside**: text, tags, records, lists, a call of a
  type's function, `if`, `match` and `for` stay outside. A plain number exists only inside a conversion: a
  parameter, a `let` and a result always have a named type, so no unwrapped
  value leaves the function.
- **The arithmetic is the primitive's.** An `int` wraps at 32 bits and a `long`
  at 64 ([Signed integers](../primitives/signed-integers)); division truncates
  toward zero and fails the program on a zero divisor, as `/` does
  ([Integer division](./operations#integer-division)). A conversion does not
  change the number, only its type.
- **Into a type with a range, a conversion is proved.** The verifier shows the
  number is in the range for every input the function admits, or rejects the
  function (K8). A conversion is never checked at runtime, and never trusted.

The check runs the function on every input, as for a guarantee
([Proved by every input](./verification#contracts-as-expressions)): `slotStart`
takes 2 rates and 60 minutes, 120 inputs, and each conversion lands in
`0..<60`. A conversion outside its range does not evaluate, so a function that
finishes on every input it admits has every conversion in range. A function
with a parameter of no finite set of values, a requirement other than a bound on
one parameter, or a platform it needs cannot prove a conversion into a type with
a range yet; it is reported, never assumed. A conversion into a type without a
range has nothing to prove.

**Guarantees are proved by every input.** Bounds do not follow a conversion, so a
function that unwraps types has each guarantee proved by running it, clause
forms such as `ensures result <= minute` included. Above, `result <= minute`
holds on all 120 inputs.

## Why this design

- **Abstract outside, visible inside.** Everywhere else a `Minute` is only a
  `Minute`. This is an abstract type, as in Haskell's `newtype` with a hidden
  constructor and Scala's opaque types, with the boundary drawn around one
  function and declared in its signature.
- **A range is a refinement.** `int in 0..<60` is the refinement type
  `{ x : int | 0 ≤ x < 60 }`. Forgetting the refinement is always safe;
  adding it back needs a proof. Lean's `Subtype` works the same way: `.val`
  unwraps and `⟨v, proof⟩` wraps. SPARK proves Ada's range conversions the same
  way.
- **No operations across types.** `Minute / SlotLength` would need a rule for
  every pair of types. A function with a conversion says it once, under a name,
  with a contract.
- **Ranged types stay strict.** A type with a range still grants only
  comparisons (O2); a conversion is the one checked way to compute with one.

## Rules

| ID  | Rule | Why | Write instead |
| --- | ---- | --- | ------------- |
| W1  | `unwraps` names declared types stored as `int` or `long`, each once | Only a number can be unwrapped into arithmetic | `unwraps Minute`, not `unwraps Point` or `unwraps Minute, Minute` |
| W2  | A conversion names a type its function unwraps | The signature shows every type the body steps inside | Add the type to `unwraps`, or remove the conversion |
| W3  | Inside a conversion, a name, part or call has a type the function unwraps, stored as the conversion's primitive | Only the listed types may be opened, and an `int` and a `long` do not mix | `unwraps Minute, SlotLength`, then `Minute(minute / length)` |
| W4  | Inside a conversion there are only numbers, `+`, `-`, `*`, `/`, parentheses around them, names, parts, calls and conversions | A plain number exists only for arithmetic | Compute the rest outside, bind it with `let`, and convert the name |
| W5  | A conversion is in a function body | Only a function declares what it unwraps | Move it into a function with `unwraps` |
| U15 | Each type `unwraps` names is converted to or unwrapped in the body | An unused permission hides what the function needs | Remove it from `unwraps` |
| K8  | A conversion into a type with a range is proved to land in it for every admitted input | A range holds wherever its type appears; a conversion must not break it | Narrow the inputs with `requires`, or convert into a type that holds every result |

`unwraps` is a keyword ([Keywords](./types#keywords)).

## In the IR

A conversion is `{"convert": value, "type": "Minute"}`. Its value has the
primitive as its type, `"int"` or `"long"`, as does each operation inside it
and each `let` the lowering adds to hold an operand. A name keeps its own type:
`minute` is `{"ref": "minute", "type": "Minute"}` wherever it is read, and a
call keeps its function's result type: `slotLength(four)` is `SlotLength`
inside a conversion too.

So a generator unwraps by comparing types: where an `int` or `long` is expected
(a `let` of that type, an operand of an operation on it, or the value of a
`convert`) and a value of a named type is given, it writes the stored number.
Around a `convert` it writes the named type:

| Where | TypeScript | Go | Java | Rust | Swift | Dart |
| ----- | ---------- | -- | ---- | ---- | ----- | ---- |
| A `Minute` where `int` is expected | `minute` | `int32(minute)` | `minute.value()` | `minute.0` | `minute.value` | `minute.value` |
| `convert` to `Minute` | `(… as Minute)` | `Minute(…)` | `new Minute(…)` | `Minute(…)` | `Minute(…)` | `Minute(…)` |
| `*` on `int` | as for a type stored as `int` | | | | |  |

No generator checks the range: K8 proved it. The IR's own semantics does not
check it either.

## Not decided yet

- Whether a function with `unwraps` must also have an `ensures`. Requiring one
  restores a check where the type rules relax, but invites a guarantee the range
  already gives, such as `result >= 0`. A stricter rule would require a guarantee
  that relates the result to an input and that the result's range does not imply.
- Proving a conversion over inputs with no finite set of values, from bounds
  instead of every input.
- `if` and `match` inside a conversion.
- Conversions in contract clauses, where arithmetic is already mathematical.

## In Lean

- **Reading**: `unwraps` is a function clause, and a type's name followed by one
  value in parentheses is a conversion, `Value.convert`
  (`ButtermilkText/Grammar.lean`). With no value, or a part's name then `=`, it
  reads as it did before conversions.
- **Checking**: `conversionErrors` in `Buttermilk/Check.lean` reads what is inside
  a conversion (W3, W4, W5); `Buttermilk/Conversion.lean` checks each function's
  `unwraps` against its conversions (W1, W2, W3, U15).
- **Meaning**: a conversion evaluates its value at the primitive and is that
  number when the type's range admits it, `SourceEvaluates.convert` and
  `Source.RunValue.convert`; arithmetic on the primitive itself is
  `unwrapped`. Evaluation stays deterministic
  (`evaluates_deterministic` in `Buttermilk/Determinism.lean`).
- **K8**, in `Buttermilk/ConversionCheck.lean`: a verified file's function that
  converts into a type with a range finishes on every input it admits, so each
  conversion it runs is in range:

<<< lean:lean/Buttermilk/Verification.lean#verified-conversions

- **Lowering**: a conversion lowers to IR `convert`, and the lowering keeps a
  function's result and calls (`lowerSource_function_preserves` in
  `Buttermilk/MatchLower.lean`, with the conversion cases added).

## Built so far

- The Lean specification: reading, checking, K8, evaluation, lowering and the
  IR, with the tests in `lean/ButtermilkTest/Conversions.lean`.
- The TypeScript, Go, Java, Rust, Swift and Dart generators, checked on
  `targets/conformance/examples/conversions.bm` against the Lean reference:
  slot starts, a part and a call read inside a conversion, a wrapping `int`
  product, and a `long` past TypeScript's safe integers.
- The tree-sitter grammar: `unwraps` is a clause, and a conversion reads as a
  call whose function is a type's name, the shape of Lean's tree. Only a type's
  name and one value read as a conversion; `Minute()` and `Minute(x = 1)` read
  as a call and a tag with parts, which the checker refuses.
