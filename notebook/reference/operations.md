# Operations

**Status:** Decided

A type has no operations until it declares them. An `op` line says which
operations a type allows:

```bm
type Meters: int
op Meters: +, -

let a: Meters = 3
let b: Meters = 4
let total: Meters = a + b
```

The arithmetic operations are `+`, `-`, and `/`. The first comparison
operators are decided below.

## Two forms

A type backed by a primitive takes the primitive's own operations, with the
short form:

```bm
op Meters: +, -
```

`Meters + Meters` gives a `Meters`. For an `int` addition, the target
determines what happens when the mathematical sum exceeds the signed
32-bit range. [Integer overflow](../primitives/integers#overflow)

A type stored as `long` can also opt into subtraction with `-`. Both operands
and the result have that same declared type. Long subtraction wraps at signed
64-bit width, like long addition.

A type with parts defines each operation on its own line:

```bm
type Point: (x: Meters, y: Meters)
op Point: + (p, q) = (x = p.x + q.x, y = p.y + q.y)
op Point: - (p, q) = (x = p.x - q.x, y = p.y - q.y)
```

`p` and `q` are both `Point`, and the result is a `Point`. Inside the body,
`p.x + q.x` uses `Meters`' own `+`.

A type with choices can grant `==` and `!=`, and no other operation
([Comparing with a choice](#comparing-with-a-choice)).

## Integer division

A type stored as `int` or `long` may grant `/` in its short `op` line.
The two operands and the result have the same declared type. The quotient
truncates toward zero. For example, `-5 / 2` gives `-2`. Division groups to
the left and binds more tightly than addition and subtraction. Operands are
evaluated left to right.

Division by zero is illegal (O11). The checker rejects a divisor it can
establish is zero. A divisor that turns out to be zero at runtime causes the
program to fail. A `long` quotient follows signed 64-bit wraparound, including
the smallest `long` divided by `-1`. An `int` quotient wraps at 32 bits for
the corresponding `int` case. Outside function bodies, use a nonzero literal
as the divisor.

Reporter can represent a timestamp and a UTC day as records with a named
integer field. A pure function on the timestamp divides the stored seconds
by 86,400 and constructs the UTC day record. It uses a field read and record
construction.

## Integer multiplication

A type stored as `int` or `long` may grant `*` in its short `op` line. The two
operands and the result have the same declared type. Multiplication groups to
the left and binds as tightly as division, more tightly than addition and
subtraction, so `a / b * b` is `(a / b) * b`. Operands are evaluated left to
right. A product follows the primitive's overflow rule: an `int` product wraps
at 32 bits and a `long` product at 64 bits
([Signed integers](../primitives/signed-integers)). A type with a range does not
grant `*`, which could leave the range (O2).

## Parentheses

Parentheses around an operation make it one operand of another. It is worked
out first, whatever the operators beside it:

```bm
type Hours: int
op Hours: +, -, /

fn wholeDays(hours: Hours, perDay: Hours): Hours {
  return (hours + perDay - 1) / perDay
}

entry fn run(hours: Hours): Hours {
  return wholeDays(hours, 8)
}
```

Nine hours at eight a day are two whole days. Without the parentheses, only
`1 / perDay` would be divided.

- **They hold one operation**, `+`, `-`, `*` or `/`, whose operands can hold
  parentheses in turn: `a - (b - c)`, `((a + b) / c + 1) * c`. The operation
  has the type its context expects, as it does without them (O9).
- **Parentheses that group nothing are an error** (P40): `(a)`, `(5)` and
  `((a + b))` say no more than `a`, `5` and `(a + b)`. Around an operation they
  are always allowed, even where the operators already group that way, as in
  `a + (b * c)`.
- **`(x = 0, y = 0)` is still a value's parts**: a name then `=` after `(` starts
  parts, and anything else an operation.
- **After a name, `(` is still a call or a tag**, on the next line too. A block
  whose last value starts with `(`, after a step that ends in a name, reads as a
  call and is refused. Bind the value with `let` and end with its name.
- **They change only how a value is read.** The IR nests operations already, so
  parentheses add nothing to it, or to what a target must support.

## Comparisons and conditionals

A type stored as `string`, `int` or `long` opts into `==` and `!=` individually.
The short form can list both with a comma. Each operator compares the exact
strings, or the numbers, held by two expressions of the same declared type. A
type with a range can grant them, since neither leaves the range. Custom
comparison bodies are deferred.

```bm
type Day: int
op Day: ==

type Due: today | anotherDay

entry fn due(deadline: Day, today: Day): Due {
  return if deadline == today {
    today
  } else {
    anotherDay
  }
}
```

A type stored as `int` or `long` can opt into each of `<`, `<=`, `>`, and `>=`
individually, using the same short form. The operands have the same declared
type and are compared in signed integer order. Strict comparisons exclude
equality. Inclusive comparisons include it. The result is a predicate used
by `if` or `else if`.

Either operand can supply the type of the comparison. A declared name, part,
or function result supplies its type. The comparison checks both operands
against that type, so `sha == "abc"` checks the literal as a `CommitSha` when
`sha` is a `CommitSha`. If neither operand supplies a type, give one a name
with a type annotation first.

```bm
type CommitSha: string
op CommitSha: ==, !=
```

An `if` or `else if` condition is one comparison, or several
[joined by `and` and `or`](#and-and-or). A comparison evaluates its left operand
first, then its right operand. The comparison is a predicate. The value of the
`if` comes from the selected branch, and each branch fits the type expected at
the `if` expression. Conditions are checked in order, and the final `else` is
required to supply a value when every condition fails. Boolean values
are outside the first version.
Conditionals can appear within value expressions in function bodies. Branch
blocks have the same local bindings and platform-call rules as match arms. A
branch ends with its value expression.

```bm
type CommitSha: string
op CommitSha: ==, !=

type RefreshPlan: defer | fetchDelta | rebuild

fn plan(publishedTip: CommitSha, base: CommitSha, mergeBase: CommitSha): RefreshPlan {
  return if base != publishedTip {
    defer
  } else if mergeBase == publishedTip {
    fetchDelta
  } else {
    rebuild
  }
}
```

### Comparing with a choice

A type with choices can grant `==` and `!=`. They ask whether a value is one of its
choices, written by name:

```bm
type Day: int
op Day: <=

type State: todo | done
op State: ==

type Task: (state: State, day: Day)
type Listing: finished | open

entry fn listing(task: Task, today: Day): Listing {
  return if task.state == done and task.day <= today {
    finished
  } else {
    open
  }
}
```

- **One side is a choice without parts**, on the left or the right. The other side is
  any value of the type. Two values are not compared with each other (IF1).
- **A choice with parts takes a `match`.** With `type State: todo | done(on: Day)`,
  `state == todo` is allowed and `state == done` is refused (IF1): it would leave open
  whether the parts count.
- **A choice has no order**, so `<` and the others are refused (O2).
- **A comparison doesn't make the choice.** A choice the program only compares with
  still needs a source ([Unused](./effects#unused)), as one with only a match arm does.
- Inside the branch the value has no new parts to read, since the choice has none. The
  verifier does not yet use what the comparison settles about later matches.

### `and` and `or`

A condition can join comparisons with the words a guarantee uses:

```bm
type Day: int
op Day: <=

type Listing: listed | hidden

entry fn listingOn(day: Day, start: Day, end: Day): Listing {
  return if start <= day and day <= end {
    listed
  } else {
    hidden
  }
}
```

- `and` holds when both sides hold, and `or` when at least one does.
- **`and` binds tighter**: `a or b and c` is `a or (b and c)`.
- **Parentheses group it another way**: `(a or b) and c`. They hold comparisons
  joined by `and` or `or`, and can hold parentheses in turn. Around a lone
  comparison, `(a < b)`, or twice, `((a or b))`, they group nothing and are an
  error (P40), as around a lone value. After the closing `)`, an operator or a
  comparison makes them parentheses around an operation, `(a + b) / 2 < c`, and
  anything else around a condition. A guarantee takes none yet.
- **The right side runs only when it decides**: after `and` when the left side
  holds, after `or` when it fails. A platform call in a side that does not run is
  not made, and a division in it cannot fail.
- Each comparison follows the rules above on its own: its operands have one
  declared type, which grants its operator. Two comparisons can have different
  types.

**It means the nested `if` it stands for.** `if a and b { x } else { y }` is
`if (if a { if b { 1 } else { 0 } } else { 0 }) > 0 { x } else { y }`, with the
numbers `1` and `0` of the primitive `int`, which no program can write there. So
each branch is written, checked and generated once, and nothing new needs a
meaning: every proof about `if` covers it. The verifier narrows
[bounds](./verification#bounds-inside-a-conditional) by each comparison that a
branch settles.

Reporter’s `completeThrough` advances its completed refresh counter only when
the finished refresh is newer and was requested. The
`targets/conformance/Reporter/complete_refresh.bm` example uses the two bounds
from that decision and exercises the equivalent reversed predicates. The
example covers signed 32-bit integers. Reporter's TypeScript permits
nonnegative safe integers, so parity checks use the range both can represent.

## Values from other values

A value can be more than a literal:

| Form           | Example          | Is                                    |
| -------------- | ---------------- | ------------------------------------- |
| A name         | `a`              | A declared value                      |
| A part         | `p.x`            | One part of a value with parts        |
| A sum          | `a + b`          | The type's `+`                        |
| A difference   | `a - b`          | The type's `-`                        |
| A literal      | `a + 1`          | Takes its type from context, as always |
| A copy         | `(p with x = 1)` | A value with some parts changed ([Copying with changes](./values#copying-with-changes)) |

A name alone is a tag when the expected type has a choice of that tag, so
`let l: Light = on` is the tag `on`, even when a value is also named `on`.
Otherwise it is a declared value.

A chain is read left to right, as in Rust: `a + b - c` is `(a + b) - c`.
Parentheses group it another way ([Parentheses](#parentheses)).

Each side of `+` or `-` takes its type from context: in
`let total: Meters = a + 1`, both `a` and `1` must be `Meters`.

Values can be declared in any order, so a value can refer to one declared later.

## Rules

| ID  | Rule | Why | Write instead |
| --- | ---- | --- | ------------- |
| O1  | An `op` line names a declared type | A name that no declaration gives means nothing | Declare it, `type Kelvin: int`, or use a declared type |
| O2  | The short form grants operations on stored and list types, and `==` and `!=` on types with choices. The defined form applies to types with parts | A primitive brings its own operations; parts need to be told how to combine | `op Meters: +`; `op Point: + (p, q) = …` |
| O3  | A type declares each operation at most once | An operation must say which definition it means | Remove the second `+` |
| O4  | `+` or `-` is used only on a type that declares it | Operations are opt-in | Add `op Meters: +` |
| O5  | Parameter names are lowercase camel case and differ from each other, or `_` for one the result never uses, which it never reads; both may be `_`; a parameter may hide a top-level value of the same name | A name must say which value it means, in its own scope ([Scope](./effects#scope)); `_` says on purpose that the result does not use it ([Unused](./effects#unused)) | `op Point: + (p, q) = …` or `(p, _)`, not `(p, p)`; `_.x` is never read |
| O6  | A name in a value refers to a declared value, or to a parameter inside an `op` body | A name that no declaration gives means nothing | Declare it, or use a declared name |
| O7  | A part access names a part of the value's type | A value has only its type's parts | `p.x`, not `p.z` |
| O8  | A value can't depend on itself, directly or through other values | It would have no value to start from | Break the loop |
| O9  | Each name, part and sum has the type its context expects | A value is checked against its type, and nothing else | `let total: Meters = a + b` with `a` and `b` both `Meters` |

As with types and values, the error for a repeat points at the second
occurrence. In `op Meters: +, +` that is the second `+`; with two
`op Point: +` lines it is the second line's `+`.

## Order of errors

Errors come declaration by declaration, in the order they are written. Within an
`op` line: an unknown type (O1), then the wrong form (O2), then its parameters (O5)
and its result. After every declaration come the operations declared twice (O3),
then the loops (O8): one error for each loop, at the loop's first value in the
file, naming the whole loop:

```
error[O8]: `a` depends on itself: a → b → a
  at 3:5
  found: `a`
  write: break the loop, so that one of these does not depend on the others
```

A value's sum is not worked out yet, so `let a: Meters = 200 + 100` is accepted;
the overflow comes when the value is computed.

## Reading

```
op     = "op" name ":" opSym { "," opSym }
       | "op" name ":" opSym "(" name "," name ")" "=" value
opSym  = "+" | "-" | "/"
value  = quotient { ("+" | "-") quotient }
quotient = term { ("*" | "/") term }
term   = "(" value ")"                   -- an operation, not a lone term
       | ["-"] number | name "(" fields ")" | name { "." name } | "(" fields ")"
```

`op` is a keyword. `+`, `-`, `/`, and `.` are punctuation. For example, `a/b`
reads as `a / b`. A minus before a number can mark a negative literal, as in
`a / -2`. The reading errors are P12–P16 and P40 ([Errors](./errors#reading-errors)).

## Layout

`buttermilk fmt` writes one space on each side of `+`, `-`, and `/`, none around `.`,
and an `op` line as `op Meters: +, -` or `op Point: + (p, q) = …`
([Formatting](./formatting), F5).

## In Lean

The rules are part of `Valid`, in
[`lean/Buttermilk/Valid.lean`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/Buttermilk/Valid.lean):
`Fits` gives O4, O6, O7 and O9 for a value at any depth, `ValidOpDecl` gives O1,
O2 and O5, `declaredOps` being free of repeats gives O3, and O8 says every value
and defined operation is accessible (Lean's `Acc`) under `DependsOn`: following
what it depends on always ends. The checker's `check_eq_nil_iff`, shown on
[Types](./types#in-lean), covers these with every other rule: it accepts exactly
the valid files.

## Not decided yet

- Equality of values with parts and lists, and of two values with choices.
- Other operations on types with choices.
- Operations across types, such as `Meters / Seconds`.
- Parentheses around the comparisons of a guarantee, `ensures (a or b) and c`.
- A part or a type's function after parentheses, `(a + b).x` or `(a + b).doubled()`.
- Other arithmetic operations.
