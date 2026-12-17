# Verification

**Status:** Proposed

A withdrawal leaves a smaller balance. Adding the amount back gives the original
balance. Both `balance - amount` and `balance + amount` have the right type, so
the type alone cannot tell us which one to return.

Let a [function](./functions) say what it needs from its caller and what it
guarantees in return. Have a verifier check both, for every permitted input.
The clauses and the `verify` command below are proposals. Buttermilk does not
read them yet.

## A function contract

The [Hoare triple](../concepts/hoare-triples) gives the mathematical meaning of this contract.

The caller must have enough money to withdraw a positive amount. The function
must leave a nonnegative balance and account for all the money.

```bm unread
type Money: int
op Money: +, -

fn withdraw(balance: Money, amount: Money): Money
  requires amount > 0
  requires amount <= balance
  ensures result >= 0
  ensures result + amount == balance
{
  return balance - amount
}
```

| Clause | Who must establish it | Who may rely on it |
| --- | --- | --- |
| `requires`, a precondition | The caller, at each call | The function, on entry |
| `ensures`, a postcondition | The function, for every permitted input | The caller, after the call |

Every clause must hold. With no `requires`, the function accepts every value of
its parameter types. A precondition can name the parameters. A postcondition
can also name `result`, of the declared return type, and its parts. Parameters
never change, so `balance` still means the balance the caller gave.

The division of responsibility comes from
[Dafny's method contracts](https://dafny.org/dafny/OnlineTutorial/guide).
An `assert` would state a fact at one point in a body. Start with the facts
that cross a call, where another function can use them. Keep
[platform contracts](./platforms) separate. A platform declares the operations
it provides, and `needs` says which platforms an entry point uses.

## What the verifier would check

For `withdraw`, start with two unknown integers satisfying the preconditions.
Substitute the returned expression for `result` in each postcondition.

```text
Given   amount > 0
        amount <= balance

Prove   balance - amount >= 0
        (balance - amount) + amount == balance
```

These are verification conditions. Lean's `omega` tactic can prove this
arithmetic. Connecting the conditions to what the Buttermilk body actually
does is a separate proof.

If the body accidentally returns `balance + amount`, the second guarantee can
fail even when every number fits. A possible diagnostic is

```text
withdraw does not guarantee that result + amount == balance
  balance = 100
  amount  = 20
  result  = 120
  120 + 20 = 140, expected 100
```

A counterexample must satisfy the preconditions and violate the claim. If the
verifier can neither prove the claim nor exhibit a counterexample, report it as
unproved. Only a proof should count as success.

## Using a guarantee at a call

Paying rent leaves a nonnegative balance. The caller can establish that from
`withdraw`'s contract alone.

```bm unread
fn payRent(balance: Money, rent: Money): Money
  requires rent > 0
  requires rent <= balance
  ensures result >= 0
{
  return withdraw(balance, rent)
}
```

Verify `withdraw` first. At the call, substitute `rent` for `amount`. Both
requirements follow from `payRent`'s own requirements. The first guarantee of
`withdraw` then proves the guarantee of `payRent`. A different implementation
of `withdraw` that meets the same contract needs no change to this argument.

Remove `requires rent <= balance` and the problem is at the call. A balance of
10 and rent of 20 would be allowed into `payRent`, which cannot then meet
`withdraw`'s second requirement.

## A function called on a value

Adding a tip should keep the currency. In the separate
[money example](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/targets/conformance/examples/money.bm),
`Money` has two parts, an amount in cents and a currency. The value before
the dot is an input like any other, so both clauses can refer to `money`.

```bm unread
fn (money: Money) withTip(tip: Cents): Money
  requires tip >= 0
  requires money.amount + tip <= 2147483647
  ensures result.amount == money.amount + tip
  ensures result.currency == money.currency
{
  return (amount = money.amount + tip, currency = money.currency)
}
```

At `price.withTip(50)`, the caller substitutes `price` for `money` and 50 for
`tip`. The proposed clauses use mathematical integers so the caller can ask
whether a sum fits before the body computes it. For a price of 500 cents in
EUR, the two guarantees together give 550 cents in EUR.

## Try it on an existing program

The [functions example](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/targets/conformance/examples/functions.bm)
already gives us three small functions to start with.

```bm
let base: Meters = 10

fn twice(length: Meters): Meters {
  return length + length
}

fn grow(length: Meters, by: Meters): Meters {
  let doubled: Meters = twice(length)
  return doubled + by - base
}

fn note(title: Body, size: Meters): Note {
  return (title = title, size = grow(size, 1))
}

let first: Note = note("first", 4)
```

### A claim about a part

Suppose we want a note to keep its title and have a nonnegative size.

```bm unread
fn note(title: Body, size: Meters): Note
  ensures result.title == title
  ensures result.size >= 0
{
  return (title = title, size = grow(size, 1))
}
```

The title comes straight from the argument. The existing `first` gives a
counterexample to the second claim. Doubling 4 gives 8, and adding 1 and
subtracting 10 gives −1. The author has to decide whether to change the
calculation, restrict the inputs, or allow negative sizes.

### A claim about arithmetic

Doubling a signed 32-bit integer fits in the same type exactly when the input
is between −1,073,741,824 and 1,073,741,823 inclusive.

```bm unread
fn twice(length: Meters): Meters
  requires length >= -1073741824
  requires length <= 1073741823
  ensures result == length + length
{
  return length + length
}
```

If lengths must also be nonnegative, use `requires length >= 0` as the lower
bound. Then `ensures result >= length` follows too. The name `Meters` alone
places no such restriction on an `int` today.

[Overflow](../primitives/integers#overflow) is the first decision to settle.
Lean evaluates with mathematical integers. For `2147483647 + 1`, Lean and
TypeScript give 2147483648 while Go and Java wrap to −2147483648.

The proposal is to require a proof that **every arithmetic step** in verified
code fits a signed 32-bit integer. Checking the final value alone misses this
case in `grow`, with `length = 1073741823` and `by = 2`.

| Step | Mathematical value | Fits |
| --- | ---: | --- |
| `twice(length)` | 2147483646 | Yes |
| `doubled + by` | 2147483648 | No |
| `doubled + by - base` | 2147483638 | Yes |

The call meets both requirements of `twice`. The addition in `grow` needs a
proof of its own.

## Building on Lean

The existing checker accepts exactly the valid files
([`check_eq_nil_iff`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/Buttermilk/Check.lean)).
For a valid ordinary function, given arguments of the declared shapes,
[`valid_nodeOK`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/Buttermilk/Eval.lean)
already establishes that its body evaluates to a result of the declared
shape. That shape does not include the integer bounds.

The new **soundness claim** would be that, for every verified function and
every input of its declared types satisfying its requirements, the body
evaluates, every result satisfies its guarantees, and every arithmetic step
stays in range. State the result part against Lean's existing `EvaluatesBody`
relation. The range part needs to account for intermediate values as well.

A standalone Lean experiment proved that a body matching `twice` evaluates to
the sum of its argument with itself, that every evaluation gives that sum, and
that the bounds above are exact. A separate test checked that the parsed
example matched the body recognized by the proof. The experiment covered that
one form of body. Generating conditions for arbitrary supported bodies and
proving the generator sound remain open.

### A first implementation

1. Decide the arithmetic rule and clause syntax here, with rule IDs. Start
   with pure functions, named parts, equality, integer comparisons, `+` and
   `-`. Keep comparisons in specifications initially. Preserve named type
   distinctions even when two types share a representation.
2. Write failing Lean tests for the examples above. Include both endpoints
   of the safe interval, the first value outside each end, the incorrect
   withdrawal, the missing caller requirement and the overflowing sum.
3. Specify the clauses in Lean. Generate conditions in dependency order,
   following [O8](./operations#rules). Immutable `let` bindings give facts
   that remain true. Only entry points can perform effects, and there are no
   loops or recursive calls to reason about yet.
4. Prove soundness and try Lean's own arithmetic automation first. Consider
   an external solver later if needed. Expose `buttermilk verify file.bm`
   after the existing `check` succeeds. Follow in the grammar and editors.

Keep the [tests](./tests). A proof about the Lean semantics covers every
permitted input. Conformance tests exercise the generated TypeScript, Go and
Java programs on particular inputs and compare them with the reference.

## Not decided yet

- How to handle unannotated functions, impossible preconditions and calls
  from entry points whose inputs come from outside Buttermilk.
- Whether to add local `assert` statements, quantifiers, proof hints or
  specifications for platform operations. Recursion would also need a way
  to prove termination.
- Whether a condition shared by every use of a type belongs on the type
  itself. [One-or-more lists](./lists) already carry the fact that makes
  `first` safe. A refinement such as the following could make every
  construction of a length establish that it is nonnegative.

  ```bm unread
  type Meters: int
    where value >= 0
  ```
