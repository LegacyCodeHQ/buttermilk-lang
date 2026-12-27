# Verification

**Status:** Decided for V1

A function can say what its caller must establish and what it promises in
return. The [Hoare triple](../concepts/hoare-triples) explains why these are
two different obligations.

## V1

Removing one item from positive stock leaves at least zero items.

```bm
type Stock: int
op Stock: -

fn removeOne(stock: Stock): Stock
  requires stock > 0
  ensures result >= 0
{
  return stock - 1
}
```

The caller must establish that its argument is positive. Inside the function
we may assume that fact. Every positive integer is at least one, so subtracting
one leaves at least zero. Changing the subtraction to `stock - 2` breaks the
guarantee at one, even if every call in the file passes five.

### Rules

| ID | Rule |
| --- | --- |
| P31 | After the result type, write the `requires` clauses before the `ensures` clauses. Either can be omitted. Compare with a signed integer literal of the subject’s representation using `>`, `>=`, `<`, `<=`, `==` or `!=`. An `ensures` clause can compare with an input. A [relational requirement](#relations-between-inputs) can compare two inputs. |
| K1 | Only a pure function can carry clauses, and its result must be backed by `int` or `long`, unless it follows [a field's range](#a-field-s-range). A function with one parameter needs it backed the same way. With any other number of parameters, each requirement names a parameter backed by `int` or `long`; other parameters are allowed and no clause names them. A receiver counts as a parameter. |
| K2 | The left side of `requires` names that parameter, or with several parameters one of them. The left side of `ensures` starts with `result`. See [Comparing the result with the input](#comparing-the-result-with-the-input) for a guarantee whose right side is the input. |
| K3 | The literal takes the left side's type and must fit its signed integer range. |
| K4 | Every call must establish the callee's precondition. An unknown argument cannot establish it. |
| K5 | For every permitted input, the function must establish its postcondition. A result the verifier cannot bound fails this check. |
| K6 | Each addition or subtraction used to prove a postcondition must stay in range, including intermediate results. |
| K7 | A guarantee `result == C when …` must not name a value `C` the function's own body returns in a `match` arm or `if` branch: it would restate the body. See [Contracts as expressions](#contracts-as-expressions). |
| K8 | A conversion into a type with a range must land in it for every permitted input. See [Conversions](./conversions). |
| K9 | A guarantee `result == T when start == T` about a fold must have a fold that starts from the parameter `start`, and every branch of its body must return the accumulator or `T`. See [A tag a fold keeps](#a-tag-a-fold-keeps). |

`requires` and `ensures` are reserved. Only the subject of `ensures` gives
`result` its special meaning. Comparisons belong to the verifier. They need
no `op`, produce no runtime Boolean and add nothing to generated code. The
subtraction in the body still requires `op Stock: -`. Format each clause on
its own line, indented two spaces, with the opening brace on the next line.

### What counts as a proof

- At a call, accept a literal or a name that resolves through immutable
  bindings to a literal. With `let available: Stock = 5`, both `removeOne(5)`
  and `removeOne(available)` meet the requirement. Reject `removeOne(0)`.
  Also reject `removeOne(stock)` for an unknown parameter, even in a
  function with no contract. A caller can use its own requirement when it passes its parameter or a name
  bound to that parameter. For example, `sell` with `requires stock > 0` can
  call `removeOne(stock)`. The same call fails if `sell` only requires
  `stock >= 0`. Whoever calls `sell` must still establish its requirement.
  Subtraction can establish a requirement when each subtraction stays in the signed 32-bit range.
- At a definition, start with all signed 32-bit inputs allowed by
  `requires`, or the full range without it. Track bounds through literals,
  names, local bindings and subtraction. For a difference, the least
  possible bound comes from subtracting the greatest right operand from
  the least left operand. Reverse the choices for the upper bound. Bounds
  can be conservative. Failure to prove a claim does not make it false.
- Without `ensures` there is no return claim to discharge. The usual type
  and usage rules still apply. Check contracts at compile time before
  emitting IR. A failure stops transpilation. Tests cannot replace a proof.

### Checking a file

Run `buttermilk check` on the
[stock example](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/targets/conformance/examples/stock.bm).
Changing `available` to zero fails at the call (K4). Changing the return
expression to `stock - 2` fails at the guarantee (K5). Checking a call
does not run the function. The same checks run before `buttermilk ir`
writes anything and whenever the language server checks a document.

In Lean, `verified_calls` proves each collected obligation for every
evaluation of its argument in a matching environment. `verified_returns`
proves that the body of a verified function with a postcondition has a
result for each admitted input, and that every such result satisfies the
clause. Both are in
[Verification.lean](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/Buttermilk/Verification.lean).
The conformance example tests the generated programs against the reference.

### Returning a call

When a function body consists of returning an ordinary call, the callee's proven
`ensures` can establish the caller's guarantee (K5). The argument must
meet the callee's requirement (K4), and the callee's lower bound must
imply the caller's. For example, `sell` can guarantee `result >= 0` by
returning `removeOne(stock)` unchanged.

### Verification results

The verifier exposes each call requirement and return guarantee with the
clause location, the place it was checked, and its outcome. Success includes
the bounds that established it. For a forwarded guarantee the verifier reports
the lower bound promised by the callee. Failures supply the existing diagnostics.

Before each function or test step, and before the return expression, the
verifier reports the bounds of visible parameters and local names. Both checks
and these facts use the same rules for literals, names and arithmetic. When
arithmetic may overflow, it supplies no bounds to later steps. A direct
argument that may overflow reports K6.

Lean proves that a successful check establishes its clause, and that each
visible bound holds in an environment modeled by its scope. The tests
exercise which scopes are reported at source positions.

### Upper bounds

A requirement can set a maximum input, and a guarantee can set a maximum
result. For example, `requires stock <= 10` admits stock of ten, while
`requires stock < 10` admits at most nine. A call or return proves an upper
bound when its greatest possible value meets the comparison.

### Equality and inequality

Equality requires exactly the stated value. Inequality excludes that value.
A closed range proves inequality when it lies entirely below or entirely
above the excluded value. A requirement such as `stock != 0` by itself
does not establish positive stock.

### Arithmetic in a clause

A clause can add or subtract signed integer literals on the left. These
operations describe mathematical integers and produce no target code. The
function body still has to prove that its runtime subtraction stays in range.

For example, `ensures result + 1 == 10` requires a result of nine.

```bm
fn removeOne(stock: Stock): Stock
  requires stock - 1 >= 0
  ensures result + 1 == stock
{
  let remaining: Stock = stock - 1
  return remaining
}
```

A postcondition can also compare that expression with the function's input,
as in `ensures result + 1 == stock`. The input and result must have the same
named type. For this relational form the verifier can recognize a body that
returns its parameter with zero or more literal subtractions. A local
binding preserves that relationship, so `let remaining: Stock = stock - 1`
followed by `return remaining` proves the same claim.

### Comparing the result with the input

A guarantee can compare the result with the input using any comparison,
with or without literal arithmetic on the left: `ensures result <= minute`
or `ensures result + 15 > minute`. Each one is a claim about the difference
`result - minute`, so the verifier bounds that difference.

It follows the branches of a returned conditional, narrowing the input in
each one as [Bounds inside a conditional](#bounds-inside-a-conditional)
describes. A branch that returns the input shifted by a literal has an exact
difference. Any other branch value uses its own interval and the input's
interval in that branch: a result from `lo` to `hi`, with the input from
`a` to `b`, differs from it by `lo - b` to `hi - a`. The difference across
the whole body covers every branch. A returned `match` is treated the same
way: the difference covers every arm, each with the input's interval
unchanged, since a match on a choice narrows no integer.

Rounding a minute down to its quarter hour is a claim of this kind.

```bm
type Minute: int
op Minute: <=

fn quarterStart(minute: Minute): Minute
  requires minute >= 0
  requires minute <= 59
  ensures result <= minute
  ensures result + 15 > minute
{
  return if 45 <= minute {
    45
  } else if 30 <= minute {
    30
  } else if 15 <= minute {
    15
  } else {
    0
  }
}
```

In the first branch the input is from 45 to 59, so `result - minute` is
from -14 to 0. Across the four branches it is also from -14 to 0, which
proves both guarantees. Returning 46 in the first branch would allow a
difference of 1 at minute 45, and the check fails K5. The diagnostic gives
the difference's range: `` `result - minute` ranges from -14 to 1 ``.
Claiming `result + 14 > minute` fails at minute 59, where the difference is
-14.

A branch with local steps is bounded as a whole: the steps' bindings give
its interval, and the verifier does not look for further branches in it.
A caller does not yet use a relational guarantee: it gains no bound on the
result from `ensures result <= minute`.

### A value of a type with a range

A name or a part whose type has a range ([Types](./types#a-range-of-values))
is in that range, wherever it came from: the platform's values are checked
where they come in, and Buttermilk makes none outside it. The verifier
narrows what it knows of the value to the range.

```bm
type Minute: int in 0..<60
op Minute: <=

platform Clock {
  in type Now: (minute: Minute)
}

fn slotStart(minute: Minute): Minute
  ensures result <= minute
{
  return if 30 <= minute {
    30
  } else {
    0
  }
}

entry fn tick(now: Now): Minute {
  return slotStart(now.minute)
}
```

The call passes: `now.minute` is a `Minute`, so it is 0 to 59. The same holds
inside a function: `minute` starts at 0 to 59 in `slotStart`'s own body, so
`ensures result <= minute` needs no `requires minute >= 0` to repeat the type.
A requirement states only what a function needs beyond its types; one such as
`requires minute <= 45` narrows the body further, and a call passing any
`Minute` then fails K4. With `type Minute: int in -1..<60` the guarantee fails
K5: the result, 0, can exceed a minute of −1.

In Lean, reading a name or a part at a type with a range evaluates only to
a value in the range, and a value has a type's shape only when it is in it.
A record read at its type is in range only when each of its parts is, at its
part's type (`admitsResult`, `admitsParts`), as the generated code checks a
record that comes in. Choices with data and list items are not yet followed.
A verified guarantee holds for every argument in its parameter's range
(`InTypeRange`), which is every argument a program can pass. A guarantee
forwarded through a direct return needs the argument's known range to lie
within the callee parameter's type range.

### Several parameters

A function with any number of parameters can carry clauses. Each
requirement names the parameter it constrains, and a call must establish
it for the argument in that position. A guarantee compares the result with
a literal, or with a parameter of the result's type. A parameter that is
not an integer, such as a choice or a string, is passed along: no clause
names it, and the body may use it.

```bm
type Minute: int
op Minute: <=

type Label: string
op Label: ==

fn slotStart(label: Label, minute: Minute): Minute
  requires minute >= 0
  requires minute <= 59
  ensures result >= 0
  ensures result <= minute
{
  return if label == "hourly" {
    0
  } else if 45 <= minute {
    45
  } else if 30 <= minute {
    30
  } else if 15 <= minute {
    15
  } else {
    0
  }
}
```

Inside the body each integer parameter starts with the values its own
requirements admit, within its type's range; another parameter has no interval. A condition on the
label narrows nothing, and the conditions on the minute narrow it as before.
Calling `slotStart(label, 60)` fails K4 at the second argument.

The single-parameter form keeps what it already has: a caller uses its
guarantee to bound a call's result, and a guarantee passes through a
returned call. A function with several parameters has neither yet: a call
to it has no known bound, and its body is checked on its own. A condition
that compares two parameters, such as `if first <= second`, narrows
neither of them.

### Composing exact changes

An ordinary unary call can carry an exact change from its input to its
result. For example, if `removeOne` proves `ensures result + 1 == stock`,
a caller with `stock >= 2` can bind `removeOne(stock)` to `remaining`,
call `removeOne(remaining)`, and prove `ensures result + 2 == stock`.

```bm
fn sellTwo(stock: Stock): Stock
  requires stock >= 2
  ensures result + 2 == stock
{
  let remaining: Stock = removeOne(stock)
  return removeOne(remaining)
}
```

The verifier checks each call's requirement with the bounds known at that
call. A caller can reuse a callee's exact change even when the callee established
it through other calls. The verifier checks each callee's body and argument
requirements before reusing its guarantee. For example, two calls to
`sellTwo` can prove `ensures result + 4 == stock` from `stock >= 4`.
With `stock >= 3`, the second call can receive one item and fails.

### Preserving a record field

A pure function can guarantee that a field on its result equals a field on
one of its inputs. Both fields must have the same named type. The receiver
of a method counts as an input. For this slice the body returns a record
literal directly and copies the promised field from the named input.

```bm
fn (money: Money) withTip(tip: Cents): Money
  ensures result.currency == money.currency
{
  return (amount = money.amount + tip, currency = money.currency)
}
```

The check compares the returned field with the original input. It makes
no claim about arithmetic in other fields. This form has no precondition.

### Bounds inside a conditional

An ordering predicate between a local integer name and an integer literal
narrows the name's existing interval in each branch. For
`if time <= 10`, the first branch has an upper bound of 10 and the `else`
branch has a lower bound of 11. The same rule covers a literal on the left.
Nested conditions intersect the bounds of their enclosing branch.

`if time == 10` leaves only 10 in the first branch, and `if time != 10` does the
same in its `else` branch. The other branch leaves 10 out. A number left out moves
an endpoint when it is that endpoint, and is otherwise remembered for a
requirement at a call: with `time` from 1 to 20, `if time != 10` meets
`requires time != 10`. It belongs to the name or field path it was read from, and
to an alias of it.

A condition [joined by `and` or `or`](./operations#and-and-or) narrows by each
comparison that the branch settles, in whatever order they are written:

| | first branch | `else` branch |
| --- | --- | --- |
| `a and b` | both hold | nothing: either may have failed |
| `a or b` | nothing: either may hold | both fail |

```bm
type Hour: int
op Hour: <, !=

fn book(hour: Hour): Hour
  requires hour > 8
  requires hour != 13
{
  return hour
}

entry fn request(hour: Hour): Hour {
  return if 8 < hour and hour < 18 and hour != 13 {
    book(hour)
  } else {
    9
  }
}
```

Without `hour != 13` the call fails K4: the known range is 9 to 17.

Two uses of a number left out are not covered yet. A caller's own
`requires hour != 13` does not meet the same requirement of a function it calls,
and a branch does not prove `ensures result != 13`.

Integer function parameters start with their declared representation's range.
A contract or an estimated initializer can also supply a starting interval.
The verifier uses the narrower interval to check calls and estimate results
inside the branch. The fact belongs to that branch and does not change the
bounds after the conditional.

### Multiple clauses

Write any number of `requires` clauses followed by any number of
`ensures` clauses. Every requirement must hold at a call, and the body
must establish every guarantee under all its requirements. The verifier
intersects the input ranges. For example, `requires stock >= 1` and
`requires stock <= 10` together admit stock from one through ten.

Each clause has its own check and diagnostic. The existing restrictions
on integer signatures and field-preservation contracts still apply.

### Adding to a record field

A field guarantee can add a same-typed integer parameter or a signed
literal to an input field, as in `ensures result.amount == money.amount + tip`.
The body must return a record literal whose field computes that sum.
A different calculation fails K5. The sum must fit the field's primitive
range for every permitted input, or the check fails K6.

This slice uses the full primitive range for each input. Adding zero to
an integer field can be proved. Adding an unconstrained tip can overflow.
Restrictions on input fields and on the combined sum are outside this slice.
The proof uses the primitive theorem that an in-range sum agrees with
mathematical addition.

### Bounds on a field sum

A method can require that the mathematical sum of a receiver's integer field and
its argument fit within the field's integer representation. Each bound is a
separate requirement. At a call, the verifier checks the bounds on the sum
before any machine integer addition takes place.

```bm
type Cents: int
op Cents: +

type Money: (amount: Cents)

fn (money: Money) withTip(tip: Cents): Money
  requires money.amount + tip >= -2147483648
  requires money.amount + tip <= 2147483647
  ensures result.amount == money.amount + tip
{
  return (amount = money.amount + tip)
}
```

For an amount of 500 and a tip of 50, both requirements hold. For an amount of
2147483647 and a tip of 1, the upper requirement fails at the call. Inside the
method, the pair of bounds guarantees that the returned addition agrees with
the mathematical sum. Each requirement uses only a single receiver field and
the method's one explicit parameter. At the call, the verifier can use a record
literal or a top-level or local name initialized with a record literal. A local
field keeps the bounds established at its initializer, using the names visible
at that binding. If it cannot
establish the receiver field's range, it rejects the call.

### Mixing a parameter requirement with field sum bounds

The same method can require `tip >= 0` alongside its lower and upper bounds on
`money.amount + tip`. The verifier checks all three requirements separately.
A tip of −1 can fail the parameter requirement even if the sum fits. A positive
tip that makes the sum too large fails the upper sum requirement. When using
the method's guarantee at another call, the verifier checks the parameter
requirement against the tip and the sum requirements against the sum.

### Inferring a field sum's lower bound

The verifier uses direct requirements on the argument to narrow its range
before bounding the sum. For `withTip`, `tip >= 0` means the sum cannot be
less than the smallest representable `money.amount`. The method can omit the
explicit lower sum bound and keep `tip >= 0` and
`money.amount + tip <= 2147483647`. Calls still have to meet both written
requirements.

### Using a field sum at the next call

A local initialized by a method call can carry the range promised by its field
sum guarantee. The verifier checks that method's requirements before using the
guarantee. If `price.amount` is 500, then `let tipped: Money = price.withTip(50)`
makes `tipped.amount` 550. A second call, `tipped.withTip(10)`, checks both
requirements against 560. If the second sum is out of range, the error points
to the second call. This rule uses the proved guarantee for the requested field
and one explicit integer argument.

### Forwarding a field sum requirement

A method can establish another method's requirements by passing its receiver
and argument directly. For example, this wrapper admits the same inputs as
`withTip` and passes those inputs to it.

```bm
fn (money: Money) addServiceTip(service: Cents): Money
  requires service >= 0
  requires money.amount + service <= 2147483647
{
  return money.withTip(service)
}
```

The upper bound can be forwarded because the field and both operands refer
to the same values at the call. A stronger bound also works. If the wrapper
omits the upper bound, or supplies a weaker bound, the call fails. A binding
that shadows either operand discards the assumption about that operand.

### Forwarding a field sum guarantee

The same wrapper can declare `ensures result.amount == invoice.amount + service`.
It returns the callee's result directly, so a matching, verified field sum
guarantee on the callee establishes the wrapper's guarantee. The receiver,
argument and two fields must match after substituting the caller's names.
The verifier still checks the callee's requirements at the call. A guarantee
about a different amount fails at the wrapper's `ensures`.

### Forwarding a field-preservation guarantee

If `withTip` promises `ensures result.currency == money.currency`, a wrapper
that returns `invoice.withTip(service)` directly can promise
`ensures result.currency == invoice.currency`. The verifier uses the callee's
checked guarantee on the result and receiver fields. The callee must declare
that guarantee. A wrapper claiming a different field will fail at its
`ensures`. Field preservation and field sums can be checked on the same call.

### Preserving a field through an ordinary function call

**Status** Decided. A wrapper returning a helper's result can reuse a
field guarantee when it passes its input directly to the parameter named
by that guarantee. Match arguments by position, even when several have
the same type. The parameter names in the two functions may differ.

For example, if `choose(fallback, source)` promises to copy the paths from
`source`, returning `choose(other, setup)` preserves the paths from `setup`.
Swapping the arguments loses that assurance. Check the helper's own
implementation at every link. A missing or unproved guarantee breaks the
chain. This rule also applies inside a returned branch.

### Returning a local with a forwarded guarantee

A wrapper can bind the call result and immediately return that binding:

```bm
fn (invoice: Money) addServiceTip(service: Cents): Money
  requires service >= 0
  requires invoice.amount + service <= 2147483647
  ensures result.amount == invoice.amount + service
  ensures result.currency == invoice.currency
{
  let tipped: Money = invoice.withTip(service)
  return tipped
}
```

The call runs at the binding. Returning that same value preserves both
guarantees. This rule covers one binding whose initializer is the call and
whose name is returned directly.

### Forwarding through two wrappers

A wrapper may rely on a matching field sum or field-preservation guarantee
that its callee forwards from another method. For example, `checkout` can use
the amount and currency guarantees declared by `addServiceTip`, which gets
them from `withTip`. Every link must declare and establish the guarantee it
passes on. If the middle method omits a clause, the outer method cannot
establish that clause by skipping the middle method. The checker follows at
most the number of functions in the file, so a cycle cannot serve as proof.

### Preserving a field after local calculations

**Status** Decided. A function may compute other fields in local bindings
before returning a record. A field copied directly from the input still
has its original value if no binding hides that input. This works for a
nested record or a list of any length because the verifier checks where
the value came from. It does not enumerate the contents. Copying a
different field of the same type fails this check.

### Preserving a field through nested returns

**Status** Decided. Check both sides of an `if` and every arm of a
`match`, including nested returns. Local calculations before a decision
or inside an arm may compute the next step without hiding the input.
Each path may return the original record or construct a record that
copies the promised field. One unverified arm prevents acceptance.
Report the path to the first such arm. This identifies the missing proof,
even when the verifier cannot produce a concrete failing input.

### Preserving a field through a conditional return

A field-preservation guarantee must hold on both paths of a returned
conditional. If the tip is zero, the method can return the original invoice
and preserve its currency. Otherwise, it can return a call whose checked
guarantee preserves that currency. Changing the currency in either branch
invalidates the guarantee.

```bm
fn (invoice: Money) checkout(tip: Cents): Money
  requires tip >= 0
  ensures result.currency == invoice.currency
{
  return if tip <= 0 {
    invoice
  } else {
    invoice.addServiceTip(tip)
  }
}
```

### Proving the amount on the zero-tip path

The same conditional can guarantee `result.amount == invoice.amount + tip`.
When the contract requires a nonnegative tip and the branch tests
`tip <= 0`, the verifier knows the tip is zero in that branch. Returning the
original invoice satisfies the amount guarantee there. On the other path,
the verifier uses the matching field sum guarantee of the returned call.
Changing the condition to `tip <= 1` leaves a positive tip on the path
that returns the invoice and fails the guarantee.

### Using the conditional amount at the next call

From an invoice with an amount of 500, `let checked: Money = price.checkout(50)`
establishes that `checked.amount` is 550. The verifier can use that value to
check `checked.withTip(10)`, whose sum is 560. It checks the first call's
requirements before using its conditional guarantee. If the second tip makes
the amount overflow, that call fails at its upper sum requirement.

### A field's range

**Status:** Decided; built, apart from the gaps listed under "What is built"

A clause can bound a parameter's number, but not a number inside a record.
Both of these fail today, though they say the simplest thing about a record:

```bm unread
type Meters: int
op Meters: +
type Square: (side: Meters)

fn grown(square: Square): Square
  requires square.side >= 0
  requires square.side <= 100
  ensures result.side >= 1
{
  return (side = square.side + 1)
}

fn (square: Square) perimeter(): Meters
  requires square.side >= 0
  requires square.side <= 100
  ensures result >= 0
{
  return square.side + square.side + square.side + square.side
}
```

Meanwhile `requires money.amount + tip <= 2147483647` works. Each record form
was added for one step of the Reporter port: copying a field, adding to one,
then bounding that sum. A field's plain range was never needed, so never built.

The decision: **a field of an integer type goes wherever a number parameter
goes in a clause.** Everything the number rules allow, a field gets: the six
comparisons, a literal on the right, literal arithmetic on the left.

- **Which fields.** A field of a parameter, `square.side`, in `requires`; a
  field of the result, `result.side`, in `ensures`. A nested numerical
  requirement such as `requires order.stock.count >= 1` can be checked at a
  call using a known nested field range, a nested record literal, or the final field's declared type range.
  A nested requirement gives the function body a range for the same path.
  Passing the same record to another function can use that range to prove
  its nested requirement.
- **Which types, first.** The field's type is backed by `int` or `long`, as a
  number parameter's is, and a literal must fit the field's own type (K3).
  Numbers come first because ranges and arithmetic carry straight over; nothing
  rules other fields out. Expression guarantees can compare a text or choice
  field for equality or inequality, such as `result.currency == "EUR"`.
  Expression guarantees can also follow a nested field. These comparisons
  use the expression verifier and its existing input-domain limits. A
  requirement can also compare a text field with a text literal or a choice
  field with a choice value. A comparison checks the whole choice, including
  its payload: `failed(code = 3)` differs from `failed(code = 4)`. A record literal or a local
  bound to one can establish either requirement. Local aliases and projections
  retain the literal values from the binding they read.

A numerical guarantee on the return value can also use a checked bound on
the field it reads. For example, after `let adjusted: Square = square.prepare()`,
`return adjusted.side` can establish `ensures result >= 1` without enumerating
every possible input record.
- **Inside the body.** A field starts with the values its requirements admit,
  as a number parameter does; a field with no requirement has its type's whole
  range. `square.side` then has those bounds wherever it is read.
- **At a call.** The argument proves a field's requirement as the field-sum
  rules already do: a record literal, a name bound to one, or a local made by a
  call whose guarantee bounds that field. A parameter passed on proves it with
  its own requirement on the same field. A field whose type has a range is in
  it, so `requires slot.start >= 0` holds for any `Minute` field. Anything else
  fails K4.
- **The boundary.** A record from a platform is unknown, so a requirement on its
  plain `int` field fails K4. The fix is not an `if` at each call but a range on
  the field's type: what is always true in the domain belongs to the type, which
  the generated code checks once where the value comes in
  ([Checking a range at the boundary](../targets/#checking-a-range-at-the-boundary)),
  failing loudly with a `BoundaryError`. A `requires` states what one function
  needs beyond its types, and is proven, never checked at runtime. K4's message
  for such a field suggests the range.
- **A field of the result.** Wherever a number result can be proven, a field of
  a record result can: a record literal, a name bound to one, a call whose
  guarantee bounds that field, an `if` or `match` whose every branch proves it,
  or a parameter whose requirement on the field is strong enough. A field the
  verifier cannot bound fails K5.
- **K1 loosens.** A record parameter is allowed, and clauses can name its number
  fields, so `perimeter`, a record in and a number out, can promise
  `result >= 0`. A record result is allowed when every `ensures` names one of its
  fields; `ensures result >= 0` on a `Square` stays an error whose message
  suggests `result.side >= 0`. Only a pure function carries clauses, as before,
  and a text, list or choice parameter is still passed along unnamed.

A function may combine field ranges with field-sum requirements and
field-preservation guarantees. Each clause keeps its existing meaning and
must be proved at the call or return where it applies.

#### What is built

```bm
type Meters: int
op Meters: +

type Square: (side: Meters)

fn grown(square: Square): Square
  requires square.side >= 0
  requires square.side <= 99
  ensures result.side >= 1
{
  return (side = square.side + 1)
}

fn (square: Square) perimeter(): Meters
  requires square.side >= 0
  requires square.side <= 100
  ensures result >= 0
{
  return square.side + square.side + square.side + square.side
}

let small: Square = (side = 5)

entry fn measure(): Meters {
  let bigger: Square = grown(small)
  return bigger.perimeter()
}
```

- **The rules apply** to a function whose clause names a field, or that takes a
  record and has plain clauses. A range requirement names an integer field of
  a parameter or an integer parameter. A range guarantee names an integer
  field of the result or an integer result (K1, K2). A function can also
  carry field-sum requirements and field-preservation guarantees.
- **Inside the body**, `square.side` starts with what its requirements admit, in
  its type's range; rebinding `square` forgets it.
- **At a call**, a record literal, a name bound to one, a parameter whose own
  requirement bounds the field, a local bound to a call, or a field whose type
  has a range proves a field requirement. A record from a platform is checked
  at the boundary, field by field: when `Meters` is `int in 0..<1000`, an
  entry point can pass a platform's `order.square` to a function requiring
  `square.side >= 0`. A local bound to a call knows the ranges the callee's body gives
  every input it accepts, when the call meets the callee's requirements: above,
  `bigger.side` is 1 to 100, so `bigger.perimeter()` passes. The same bounds
  are available when the initializer is a method call, such as
  `let bigger: Square = small.grow()`. The receiver is checked along with the
  other arguments before the verifier uses the result's bounds.
- **A field of the result** is proven when the body, through its integer `let`s,
  returns a record literal or a parameter with known field ranges.

In Lean, a scope can carry field ranges beside its names (`FieldScope`, with
`FieldModels` saying each range holds for the record bound to its root).
`verified_field_calls`, `verified_range_field_return` and
`verified_range_return` state the guarantees.

A conditional can prove a lower bound on a returned field when its first
branch returns a field with a known range and its other branch returns the
original record. For `atLeastOne`, the test `square.side <= 0` establishes
`square.side >= 1` on the other path. Both paths must meet the guarantee.
For an upper bound, the comparison `square.side <= 99` establishes the
bound on the branch returning the original record. If the other branch
returns `(side = 99)`, the result guarantees `result.side <= 99`.
A caller can use this upper bound to meet a field requirement. It gives
no lower bound.

A field guarantee can also use facts about a returned local record. For
example, after `let adjusted: Square = square.atLeastOne()`,
`return adjusted` meets `ensures result.side >= 1`. That lower bound alone
does not establish `result.side >= 2`.

A caller can use that proved field bound after checking the method's
requirements. For example, `let prepared: Square = square.prepare()`
lets `prepared.acceptPositive()` meet `requires square.side >= 1`.
Each method in the chain must establish its own guarantee from its body.
A previously proved field bound can discharge a receiver requirement in
that chain. If the next method's result bound can be derived without using
that requirement inside its body, the caller can keep both checks connected.
A method that returns its receiver unchanged can also preserve the bound
that came in on the receiver. The same holds when the method builds a record
and copies the field unchanged, such as `return (side = square.side)`.
Copying the field carries its lower bound even when the field has no
declared upper bound. For built-in `int` addition, writing
`return (side = square.side + 0)` preserves the same bound. The verifier
uses the fact that adding zero leaves the value unchanged.

A returned `int` field can also subtract a nonnegative literal from a known
input field. When the caller's lower bound makes that subtraction safe, each
known endpoint shifts by the amount subtracted. For example, a lower bound
of 1 for `square.side` gives a lower bound of 0 for `square.side - 1`.

When a field's declared range supplies one endpoint and an earlier call
proves the other, a later method can use both to establish its requirements.
Its result guarantee can then depend on those requirements. For example,
a field of type `int in 0..<100` with a checked lower bound of 1 can enter a
method requiring `side >= 1`, and the method can use that bound when it
computes its result.
The caller can also write `acceptPositive(square.prepare())` when
`acceptPositive` takes a `Square` argument. The same field bound is available
without first naming the result of `prepare()`. Ordinary calls such as
`prepare(square)` and method calls with additional arguments use the same
rule. Each argument, including the receiver, must meet its requirements.

Returning a checked method call directly keeps its field bound. For example,
`return square.prepare()` establishes `ensures result.side >= 1` when
`prepare` establishes that guarantee and its requirements hold.

Returning a local record also keeps the field ranges established when it
was built. For example, with `requires side >= 1`,
`let adjusted: Square = (side = side)` followed by `return adjusted`
establishes `ensures result.side >= 1`.

A field's type range and its checked guarantee are both available at a
call. For a field of type `int in 0..<100`, the type proves an upper bound
of 99 and a method guarantee can separately establish a lower bound of 1.

A returned `if` or `match` establishes a field bound when each arm
establishes that bound. For example, arms returning `(side = 1)` and
`(side = 2)` establish both `result.side >= 1` and `result.side <= 2`.
Each arm can use its local bindings. The verifier may keep a weaker bound
that covers all arms.

### Comparing the result of a pure entry point with an input

An entry point that declares no platform needs can compare a numeric result
or a numeric field of its result with an input or an input field. For example,
an auction command can write
`ensures result.auction.deadline == auction.deadline`. This checks that every
return preserves the deadline, even when the command constructs a new auction
record. The same numeric comparison rules apply as for pure helpers (K2, K5).
The effect verifier still checks entry guarantees about calls and platform
observations.

### Entry point guarantees about calls

**Status** Decided. For each completed source execution, count calls of
a named platform or operation in the ordered trace. For example,
`ensures calls(Git) == 0 when action == cancelDialog` excludes every
Git operation. `ensures calls(Git.inspect) == 1` counts only inspections.
For exact counts, the verifier checks all compatible arms of a match,
including nested matches. A choice name in a guard selects a tag regardless of payload.
A guard may also name one tagged part, as in
`configuration.onboarding == onboardingAt(step = repositoryStep)`.
Conjoin tag checks on distinct parameters with `and`. A missing projection
does not satisfy a guard. Pure path reads and pure helper calls with
path arguments contribute no calls. The check visits up to 256 steps and
decisions per path, including the return. It rejects longer paths, loops,
and unsupported expressions.

A tag check on the left of an entry point's `and` guard gives the rest of
the guard access to that choice's fields, as in a match arm. For example,
`ensures result == defer when comparison == compared and comparison.head != pinnedTip`
owes deferral for a comparison with a different head. An inconclusive
comparison does not satisfy the tag check, so the guard does not read its
head. A field of a choice requires a preceding tag check on that input.

A guard can compare two input paths of the same text type with `==` or
`!=`. The verifier uses that fact to select a branch of a matching text
comparison in the body. At a conditional whose outcome it cannot determine,
it checks both branches. The guarantee still applies only to completed
runs whose inputs satisfy the entire guard.

An entry point can also guarantee an exact choice whose named fields copy
its inputs. In `ensures result == fetchDelta(base = publishedTip, head = pinnedTip) when …`,
the guarantee requires the `fetchDelta` tag and both specified values.
The verifier follows the input guard through the entry point's decisions
and checks each reachable return against the declared field order and
input names. It rejects a return that swaps the inputs or substitutes a
local binding for one of them.

Use `ensures calls(PageRequests.fetchOnce) <= 3` to allow up to three
calls on each completed execution. The upper-bound check adds the counts
of expressions and steps that run in sequence. For a decision, it uses
the largest bound of any arm. It may count every arm as possible even
when the guarantee has an input guard.

A `for` expression contributes the calls in its collection and initial
value once. It adds the maximum calls per iteration multiplied by a
known bound on the number of items. The checker can read the size of a
list literal or a half-open range with literal endpoints, including
a top-level value defined with either literal. Local bindings preserve
known sizes when they name these collections. Loop bindings and platform
answers do not supply size bounds. A local name takes precedence over a
top-level value of the same name. An unknown collection size or exhausted
checking budget leaves the guarantee unproved.

An entry can also guarantee which choice it returns. For example,
`ensures result != allowed when access == blocked` excludes an allowed
request whenever the entry receives blocked access. The verifier checks
which arms the input guard permits and whether each return satisfies
the guarantee. A direct tag return needs no platform promise.

A call limit may name an entry parameter whose integer type has a
nonnegative range. For example,
`ensures calls(Backfill.fetchCommitPage) <= budget` limits the calls to
the caller's budget. The checker can use that parameter as the upper
endpoint of a range starting at a nonnegative literal, as in
`0..<budget`. The range has at most `budget` items on a completed run.
The checker tracks a fixed number of calls plus a multiple of the budget.
It can multiply a fixed number of calls per iteration by the budget,
or repeat a budget-dependent body a fixed number of times.

A call guarantee can also compare the rest of a completed call trace
with a platform operation. `nextCallOrEnd(Backfill.saveCheckpoint)`
allows the trace to end at a selected save. If it continues, the very next
platform call must match the operation and arguments on the right.
`onlyRemainingCall(Backfill.saveCheckpoint)` requires that operation
to run once as the entire remainder of the trace.
`nextCall(Backfill.fetchCommitPage)` requires an immediately following
call and permits further calls after it. The expected call can occur in
the same iteration as the selected reply.

A selected reply can also require a quiet return. Write
`ensures remainingCalls(Backfill.saveCheckpoint) == 0 and result == retrySave when reply == leaseRejected`.
Every completed delivery with that reply makes no later call and returns
`retrySave`. The result in this form is a nullary choice of the declared
result type. This rule also applies to a query outside a fold. The checker
follows the selected reply through the bindings and match arms that lead
to the entry point's return.

In these guarantees, `reply` is the answer to the particular call on the
left. Use `when` to select its tag and the tags of its named parts. For
example, `when reply == leaseSaved and reply.updated.checkpoint == paging`
selects a successful save whose checkpoint has another page. Expected
arguments can name paths from that reply or from `request`, the
arguments of the selected call. In a claim about
`Backfill.fetchCommitPage`, `request.lease` denotes the value passed as
its `lease` argument. A `when` guard can select tags in either the reply
or the request. To relate an argument to a later call, the checker
tracks named arguments through local bindings and projections.
The rule applies to each matching call occurrence, including repeated
calls to the same operation.

The checker follows a selected reply through local bindings, a matching
arm, pure helpers, and a sequence of folds. When an entry point returns
a match directly, each arm can establish its own reply guarantees,
including guarantees that span several iterations of a fold in that arm. Any fold in the sequence can
supply the reply. For a reply inside a nested fold, the checker also
checks the remaining inner iterations and the rest of the outer iteration.
A quiet fold can pass the reply on when each iteration preserves the
facts needed from its accumulator.

A later fold under `nextCallOrEnd` can make the expected call on its first
iteration. The continuation still has to satisfy the rule if that fold
has no items. Under `onlyRemainingCall`, a later fold over a one-element
list can make the required call when the checker also establishes that
the rest of the delivery stays quiet. Unrecognized control flow leaves
the guarantee unproved.

An entry point may also return the answer to a query immediately after
a command on the same platform. For parameterless operations, reuse an
explicit promise comparing that query with a nullary choice by equality
or inequality. The returned status is guaranteed only on traces where
the platform honors that promise. No assumption string establishes a
guarantee. Keep the generated tests of the implementation.

### Guarantees for a tagged result

**Status** Decided. In a guarantee such as
`ensures result.original == setup when result == problem`, the guard
selects the result by its tag. It does not compare a payload with an
empty record. Read the selected field only for matching results.

The verifier checks direct copies of a parameter and literal choices
inside returned records, such as
`ensures result.setup.phase == done when result == closed`.
It checks every matching return in nested decisions without enumerating
the parameter values. The selected tag and field must exist and the types
must agree. Keep platform operations outside these pure decisions.
If cancellation and success share a tag, give the two operations their
own contracts. The tag alone cannot distinguish them.

A local bound to `square.atLeastOne()` also carries the checked lower bound
on its result field. A subsequent `adjusted.acceptPositive()` can use that
bound to establish `adjusted.side >= 1`. A requirement for `side >= 2` still
fails. This evidence has only a lower endpoint.

A local that names an existing record carries that record's field bounds.
After `let saved: Square = adjusted`, a call can use the same lower bound for
`saved.side` that it could use for `adjusted.side`. A one-sided bound still
has only its original endpoint.

### Excluding a result under an ordering guard

A pure function can rule out a nullary result when two numeric inputs or
input fields are ordered. Reporter's eligibility helper uses
`ensures result != allowed when now < retry.earliestAttempt`.
The claim applies to every input whose guard holds, including every slot
and retry phase. The verifier follows the branches selected by the input
comparison. Where it cannot select an arm, every reachable arm must rule
out the excluded choice. This checker follows step-free conditional returns
and accepts a declared choice at the end of each checked path.

An integer equality can supply both directions of an order. A conjunction
can also fix the nullary choice of an input or a field, in either order.
For `ensures result != allowed when slot == retry.slot and retry.phase == deferred`,
the equal slots exclude both strict ordering branches. The phase guard follows
an immutable binding of `retry.phase` into the `match` and selects `deferred`.
Rebinding an input discards facts about its old value.

Two numeric comparisons in a conjunction both apply to the same inputs.
For `ensures result != blocked when retry.slot < slot and retry.earliestAttempt <= now`,
the first fact rules out an older slot and selects the later-slot return.
The other fact rules out an early timestamp before that return.

### A tag a fold keeps

**Status:** Decided. A fold can promise that a tag, once reached, stays.

```bm
type DailyCount: long
op DailyCount: <=

type ActivityDay: (count: DailyCount)
type ActivityDays: list<ActivityDay>
type MonthMembership: keptRepository | omittedRepository

fn stillKept(days: ActivityDays, start: MonthMembership): MonthMembership
  ensures result == keptRepository when start == keptRepository
{
  return for day in days with membership = start {
    if day.count <= 0 {
      membership
    } else {
      keptRepository
    }
  }
}
```

The fold starts from `start`. Every branch of its body returns either the
accumulator unchanged or `keptRepository`. So once the accumulator is
`keptRepository`, each later step keeps it, and a fold that starts there ends
there. Lean proves this by induction over the items the fold visits, for any
number of items, so the verifier does not run the function.

The verifier accepts the guarantee when all of these hold (K9):

- The function is pure and its body is a single `for` expression whose
  initial value is a parameter of the result's type.
- The guarantee is `result == T when start == T`, where `start` is that
  parameter and `T` is a tag of the result's type without parts.
- Every branch of the loop body, through `if` and `match`, returns the
  accumulator or `T`, with no steps of its own.

A body that can return another tag, or a value it computes, breaks the
promise. So does a fold that starts from anything but the guarded parameter:
the guard would then say nothing about where the fold starts.

In Lean, `fold_keeps` proves that a fold whose body keeps `T`, and that starts
with `T`, ends with `T`. `keptFold_claim_sound` proves that a guarantee K9
accepts holds on every run of the function, on arguments of its parameters'
shapes. Both read runs through the source semantics. `claimOutcome_sound` says the
same of the evaluation the other checks reason about, which runs a `for` too. The
example runs in
`targets/conformance/examples/kept_fold.bm`.

The guarantee says nothing about the items yet. Saying that a fold reaches
`T` when some item meets a condition needs a way to mention the items, which
is not decided. Until then no Reporter fold uses K9: each starts from a fixed
tag, not a parameter.

### Contracts as expressions

**Status:** Decided. Built for guarantees; built so far is listed at the end.

A clause's grammar was its own: a subject, a comparison, and a literal or the
input plus fixed numbers. Each new kind of claim needed a new clause form and a
new verifier rule, and a rule as plain as where a minute's slot starts could not
be written. A guarantee can now be a comparison of two expressions written in
Buttermilk:

```bm
type Minute: int in 0..<60
op Minute: <=

type PushesPerHour: four | six

fn slotLength(pushesPerHour: PushesPerHour): Minute {
  return match pushesPerHour {
    four => 15
    six => 10
  }
}

fn slotStart(pushesPerHour: PushesPerHour, minute: Minute): Minute
  ensures result <= minute
  ensures result == minute / slotLength(pushesPerHour) * slotLength(pushesPerHour)
{
  return match pushesPerHour {
    four => if 45 <= minute {
      45
    } else if 30 <= minute {
      30
    } else if 15 <= minute {
      15
    } else {
      0
    }
    six => if 50 <= minute {
      50
    } else if 40 <= minute {
      40
    } else if 30 <= minute {
      30
    } else if 20 <= minute {
      20
    } else if 10 <= minute {
      10
    } else {
      0
    }
  }
}

entry fn run(pushesPerHour: PushesPerHour, minute: Minute): Minute {
  return slotStart(pushesPerHour, minute)
}
```

- **An expression** is an integer or text literal, a parameter or a part of one,
  `result` or a part of it, a tag, `+`, `-`, `*` and `/`, or a call to a
  function that is no entry point, whose values are names or numbers.
- **Arithmetic is mathematical:** no `op` line is needed, and a type with a
  range may appear in it. A called function runs as it runs anywhere. Dividing by
  zero makes the guarantee false.
- **The comparison** is `<`, `<=`, `>`, `>=`, `==` or `!=` between two integers,
  or `==` and `!=` between two values, such as a result and a tag:
  `ensures result != retrySync`.
- **A bare name** is a parameter, `result`, or a tag of the type it is compared
  with (K2). A tag that has parts is compared by its name alone: `result == late` holds of
  `late(days = 2)`. Inside a written value, `got(what = moved)`, every part of a tag has to be
  written (K2).
- **A clause form is read as one:** `ensures result <= minute` keeps its own
  proof by ranges. A guarantee the clause forms do not read, and every guarantee
  after it, is read as an expression. So is a clause form on a function the clause
  forms cannot prove, one whose result is no integer or whose one parameter is no
  integer: `ensures result >= 15` on a function of a record is proved by every
  input.
- **A tag or a record written with parts** is a value too:
  `ensures result != finished(outcome = pushed)`. Its parts are named as its type
  declares them (K2).
- **`and`, `or` and `when`.** Comparisons join with `and` and `or`, `and`
  binding tighter, and `when` writes the condition a guarantee is owed under:

  ```bm
  fn notificationStep(shown: Shown, outcome: SyncOutcome, attempt: Attempt): NotificationStep
    ensures result == showNew or result == updateShown when attempt == retry and resultOf(outcome) == failed
  {
    return failureStep(shown, outcome)
  }
  ```

  On an input where the condition does not hold, nothing is owed. A comparison
  whose sides do not compare, such as a tag with a number, fails the guarantee,
  in its condition too, so no input escapes it that way. Two sides whose types are
  known compare only when the types are the same or both are numbers (K2).
- **`for`** says a guarantee is about every item of a list:
  `ensures result >= row.day for row in rows`. See
  [A guarantee for every item](#a-guarantee-for-every-item). With `when` after the
  list, it is about [some items](#a-guarantee-for-some-items). The list can be `result`,
  for [every item returned](#a-guarantee-for-every-item-returned).
- **A guarantee restates no body (K7).** `result == C when …`, where the body
  itself returns `C` in one of its `match` arms or `if` branches, only copies the
  way the body takes to `C`, and is rejected. A guarantee earns its place by saying
  what no line of the body says: above, `showNew` and `updateShown` come from
  `failureStep`, and the rule holds only because `resultOf`, `escalation` and
  `failureStep` agree. The check catches a condition copied to a written value; it
  cannot tell every restatement, such as a guarantee that recomputes the body's
  arithmetic step for step.

**Proved by every input.** When each parameter takes finitely many values, the
verifier runs the function on each combination that meets the requirements, up
to 100,000, and checks the guarantee on each result. A type with a range takes
each number in it; a type with choices takes each tag with every value of its
parts, so `showing(outcome: Outcome)` takes one `showing` for each outcome; and a
record takes every combination of its parts' values. A type that holds itself,
directly or through others, has no finite set of values.
`slotStart` takes 2 rates and 60 minutes, 120 inputs. A guarantee that fails
names the input: moving the `six` boundary from 50 to 51 gives `for
pushesPerHour = six, minute = 50 the result is 40`. A
parameter with no finite set of values, or a requirement other than a bound on
one parameter, is reported, never assumed (K5).

This is a proof, not a test: `domainOf_complete` shows every value of a
parameter's shape is among those run, and evaluation is deterministic, so the
result each run computes is the function's only result. `verified_claim` in
`Buttermilk/Verification.lean` states it for a verified file.

Built so far:

- **Multiplication**, `*` ([Operations](./operations#integer-multiplication)).
- **Evaluation is deterministic**: in a valid file, a value in an environment and
  at a type evaluates to at most one result, and so does a body
  (`evaluates_deterministic_of_valid`, `body_deterministic_of_valid` in
  `Buttermilk/Determinism.lean`).
- **Guarantees as expressions, proved by every input**, as above.

A requirement can compare two inputs. General arithmetic expressions in
requirements are deferred.

A text inequality can guard the preservation of an entire input record.
For `ensures result == access when access.installationId != id`, the
verifier follows the branch selected by the same text comparison and
checks that it returns the original record. It compares the named text
values by equality. The operands have the shape of text, as defined by
their storage type.

### Deferred

Revisit whether the two clauses should stay independently optional.
Using a callee’s postcondition in larger expressions, multiple parameters in numeric contracts,
logical operators, using a relational guarantee at a call and platform contracts are outside V1.

## Long deadlines

`targets/conformance/Reporter/retry_deadline.bm` models the 30-second retry
delay after Reporter's second page failure. The input bound leaves thirty seconds
of room within `long`. The verifier checks the addition with signed 64-bit bounds
and proves the result is exactly thirty seconds after the input.

### Reporter page retries

`targets/conformance/Reporter/page_retry.bm` ports Reporter's
`recordPageFailure` policy. An older slot or a time before the current deadline
keeps the state. An eligible failure in a newer slot starts the sequence
again. Within a slot, the first two failures schedule waits of five and
thirty seconds, and the third defers the retry.

Reporter accepts nonnegative safe integers for timestamps. The deadline
guards use that API's upper limit so the results agree across the shared input
range. `recorded` carries the resulting state and `deadlineOutsideRange`
represents the range error Reporter raises when it tries to schedule a
deadline it cannot represent. The generated TypeScript agreed with Reporter
across 28,900 combinations of retry phases, slots and timestamps, including
1,860 cases where Reporter raised a deadline range error.

## Earlier proposal

The rest of this page records the wider design for discussion. Examples
using equality, `<=`, several clauses or parameters, and the separate
`verify` command are proposals beyond V1.

A withdrawal leaves a smaller balance. Adding the amount back gives the original
balance. Both `balance - amount` and `balance + amount` have the right type, so
the type alone cannot tell us which one to return.

Let a [function](./functions) say what it needs from its caller and what it
guarantees in return. Have a verifier check both, for every permitted input.

## A function contract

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

An addition with an in-range sum has a portable result. When that sum
exceeds the signed 32-bit range, the result follows the target. For
`2147483647 + 1`, Lean and TypeScript give 2147483648 while Go and Java
wrap to −2147483648. [Integer overflow](../primitives/integers#overflow)

A portable guarantee that depends on an addition needs an in-range sum at
that step. Checking the final value alone misses this case in `grow`, with
`length = 1073741823` and `by = 2`.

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

### Extending the verifier

1. Decide the arithmetic rule and clause syntax here, with rule IDs. Start
   with pure functions, named parts, equality, integer comparisons, `+` and
   `-`. Keep comparisons in specifications initially. Preserve named type
   distinctions even when two types share a representation.
2. Write failing Lean tests for the examples above. Include both endpoints
   of the safe interval, the first value outside each end, the incorrect
   withdrawal, the missing caller requirement and the overflowing sum.
3. Specify the clauses in Lean. Generate conditions in dependency order,
   following [O8](./operations#rules). Immutable `let` bindings give facts
   that remain true. Only entry points can perform effects, and no function
   calls itself (O8). In a [`for` expression](./for), the verifier checks
   each call in the body, but knows nothing about the item or the
   accumulator, so a requirement that depends on one fails. The loop's
   result has no bound either, apart from [a tag](#a-tag-a-fold-keeps) or
   [a comparison](#a-comparison-a-fold-keeps) that every turn keeps.
4. Prove soundness and try Lean's own arithmetic automation first. Consider
   an external solver later if needed. Expose `buttermilk verify file.bm`
   after the existing `check` succeeds. Follow in the grammar and editors.

Keep the [tests](./tests). A proof about the Lean semantics covers every
permitted input. Conformance tests exercise the generated TypeScript, Go and
Java programs on particular inputs and compare them with the reference.

## Not decided yet

- How to handle unannotated functions, impossible preconditions and calls
  from entry points whose inputs come from outside Buttermilk.
- Whether to add local `assert` statements, quantifiers beyond
  [a guarantee for every item](#a-guarantee-for-every-item), proof hints or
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

## Relations between inputs

**Status** Decided. In a pure function, `requires amount <= balance`
compares two different parameters of the same integer-backed type.
The right side may also be one field, as in
`requires start <= now.minute`. All six comparisons have their usual
mathematical meaning. Comparisons across different units are rejected.

A call must establish each relation. Independent bounds suffice when every
pair in the two ranges satisfies the comparison. A wrapper may also use
its requirements, branch guards, and comparisons established by helper
calls. Missing evidence is an error.
The finite verifier checks expression guarantees only for argument tuples
that meet both the literal and relational requirements.

Entry points cannot impose these obligations on external callers. Arithmetic
expressions in a relational requirement remain deferred.

## Bounds through record helpers

A strict integer cutoff at 100 gives the same upper bound as an inclusive
cutoff at 99. When two analyses establish bounds for the same returned
field, use both. A failed requirement reports the available endpoint.

A built-in shift by a literal can carry a field's bound to the returned
field or scalar when the known endpoint in the direction of the shift
establishes that the arithmetic fits. Use the same rule for a named
receiver and a receiver returned by another call. Each call in a chain
can carry the bound on to the next call.

For a field stored as `long`, a numeric field read must fit signed 64-bit
storage. For one built-in addition or subtraction by a literal, use the
known upper bound when the shift increases the value and the known lower
bound when it decreases the value. The field's storage supplies the
opposite endpoint. A zero shift preserves the known bounds. This applies
to a returned record field and to returning the arithmetic result
directly. The storage limits do not appear as new contract facts. If the
known endpoint leaves room for overflow or underflow, the verifier
cannot use the shift to establish a guarantee or a later requirement.

## Ordering guards on record fields

A comparison between a field and a literal narrows that field
inside each branch, alone or [joined to others](#bounds-inside-a-conditional). For example, in the first branch of
`if square.side < 9223372036854775807`, the verifier knows the side is at
most 9223372036854775806. It checks each arithmetic step against the
range known on that path. Using `<=` instead still allows the maximum and
cannot justify adding one.

A field's existing interval supplies the other endpoint. For a numeric
guarantee on a conditional return that compares a parameter's `long`
field, the parameter's signed storage range supplies the starting
interval even without a written requirement. These bounds are local to
the branch and are forgotten when its record name is rebound.

The same branch interval is used when checking requirements at calls and
arithmetic in a returned record field. A strict guard can establish a
callee's requirement, and an inner guard can further narrow the interval.
Reversing the operands or taking the other branch uses the corresponding
ordering. A field guard applies only to the record name and field path it
mentions. Another field or record keeps its own interval.

A guard does not narrow the record after the conditional. When both
branches return a record with known bounds, the joined result covers both
branches and can establish a requirement on that result. This includes a
branch that returns the original record under its guard.

A typed record binding gives a guard the same starting point whether it
comes from a parameter, a local value, a helper call, or a platform reply.
When an ordering guard reads a field stored as `long`, the signed range
comes from that read. It does not imply a narrower guarantee from the
helper or platform. A new binding uses its own declared type and values.

A field stored as `int` has no starting range, since a target may hold a sum
beyond it. There a requirement at a call uses only the ends that the comparisons
gave. `if 0 < task.hours` meets `requires hours > 0`, and does not meet
`requires hours <= 2147483647`:

```bm
type Hours: int
op Hours: <

type Task: (hours: Hours)

fn plan(hours: Hours): Hours
  requires hours > 0
{
  return hours
}

entry fn start(task: Task): Hours {
  return if 0 < task.hours {
    plan(task.hours)
  } else {
    1
  }
}
```

Arithmetic uses whichever ends are known, when its result must fit the
representation. After `if 1 < task.hours`, the call `plan(task.hours - 1)` is
accepted: taking one away cannot pass the largest number. `plan(task.hours + 1)`
is not, because it could, until a comparison gives an upper end. A `long` wraps,
so arithmetic on one needs both ends, and every `long` that is read starts with
its own. The same ends pass through a conditional value and a name:
`let rest: Hours = task.hours - 1` keeps them for `rest`. Guarantees on a result
do not use them yet.

A loop's item and its accumulator start each turn with nothing known. A comparison
inside the loop narrows either of them, or a field of the item, for the rest of that
branch. In `for task in tasks with total = 0`, the branch after `if 0 < task.hours`
can call `plan(task.hours)`. The next turn has to check again.
Arithmetic and calls can use the refined interval only on the selected
path.

## Ordering guards between values

Inside an ordering branch, the comparison on two named values can prove
a call's relational requirement. The values can be names or fields.
The other branch gets the complementary order. Swapping the operands
swaps the order. A chain of comparisons can prove an order between its
ends, and a strict link makes the resulting order strict. Where two values are
equal, each is at most the other. Where they differ, no order follows.

A local alias denotes the same value or field path as its source.
Rebuilding a record creates a different value. A comparison applies
only inside the branch where it holds, and rebinding an input drops
comparisons that referred to its old value.

A chain can mix ordering guards, the caller's relational requirements,
and comparisons supplied by a helper's guarantees. A helper contributes
an unconditional comparison between its returned number and a named
argument or field path when the guarantee passes its check and the call
establishes all the helper's requirements. For example,
`requires quantity <= reserved` and a branch guard
`reserved <= stock.available` together establish
`quantity <= stock.available`. The same strictness and alias rules apply
to every link.

## Ordering guarantees on returned values

A pure function can establish an expression guarantee such as
`ensures result <= stock.available` by comparing the path it returns
with an input path. Use the function's relational requirements, the
ordering guards on that return path, and comparisons from checked
helper calls. A local alias keeps its source path. For a conditional
return, every branch must establish the requested comparison using
its own facts. A non-strict comparison does not prove a strict one.

A returned path is read as a number, and the guarantee names an input
as it was passed. The proof checks the scopes against evaluation. Facts
taken from helper guarantees are available only for a call whose
requirements hold and whose guarantee has been established. A field
in a helper guarantee follows the actual argument, so a comparison
with `stock.available` can transfer through a caller’s record alias. The return
proof uses the helper’s guarantee on its evaluated arguments. If the existing range check already proves
a comparison, keep its range evidence for callers. If it cannot,
try the ordering proof before reporting the original failure.

### Direct calls and match returns

A directly returned helper call can establish the same numeric comparison
as a local bound to that call. The same requirements must hold before
the helper's guarantee is available. A match must establish the
comparison in every arm, using that arm's own bindings and guards.

### A conditional saved to a local

If every outcome of a conditional establishes the function's comparison
with the original input, that comparison follows the name bound to the
conditional's result. The result can be returned under an alias.
One branch that fails the comparison prevents the binding from carrying it.

### A comparison a fold keeps

A fold establishes the comparison when both of these do:

- Its start: `day` below is at least `day`.
- Each turn's result, taking as known that the turn's start does: when `latest` is at
  least `day`, so is `later(latest, milestone.day)`.

```bm
type Day: int
op Day: <

type Milestone: (day: Day)
type Milestones: list<Milestone>

fn later(a: Day, b: Day): Day
  ensures result >= a
{
  return if a < b {
    b
  } else {
    a
  }
}

fn estimate(milestones: Milestones, day: Day): Day
  ensures result >= day
{
  return for milestone in milestones with latest = day {
    later(latest, milestone.day)
  }
}

entry fn launchDay(milestones: Milestones, day: Day): Day {
  return estimate(milestones, day)
}
```

The collection can be empty, so the start has to establish the comparison on its own.
Nothing is known of the item, or of the turn's start beyond the comparison. A turn that
returns `milestone.day` alone is refused, since it can be earlier than `day`. So is
`latest + milestone.day`, since a sum of two numbers can be less than either.

The body can use everything a return can: an `if`, a `match`, a local value, a checked
helper, or another fold. A fold saved to a local carries the comparison too.

Lean proves this by induction over the turns, for any number of items
(`SourceEvaluatesFor.keeps`), as part of `returnRelationProved_sound`. The example is
`targets/conformance/examples/fold_bounds.bm`.

### A comparison under a condition

**Status:** Decided. Built for the conditions described here.

A guarantee can be owed for some inputs alone. Only an open milestone waits for today:

```bm
type Day: int
op Day: <

type Progress: open | done
type Milestone: (day: Day, progress: Progress)

fn later(a: Day, b: Day): Day
  ensures result >= a
  ensures result >= b
{
  return if a < b {
    b
  } else {
    a
  }
}

fn heading(milestone: Milestone, today: Day): Day
  ensures result >= milestone.day
  ensures result >= today when milestone.progress == open
{
  return match milestone.progress {
    open => later(milestone.day, today)
    done => milestone.day
  }
}

entry fn expectedDay(milestone: Milestone, today: Day): Day {
  return heading(milestone, today)
}
```

The `done` arm shows the condition false, so nothing is owed there. Every other path has to
have the comparison: swapping the two arms is refused (K5). A guarantee with a list,
`for task in milestone.tasks when milestone.progress == open`, skips such paths too.

The condition is written and refuted as it is for [some items](#a-guarantee-for-some-items),
over parameters. The comparison is between a part of the result and a part of a parameter, both
numbers. Not built: an amount added to the right side.

A caller has such a guarantee where a function it calls does. The called function's input has to
be given the same parameter, or part of one, that the caller's guarantee names, and its condition
has to follow from the caller's, or from the branches around the call:

```bm fragment
fn expected(milestone: Milestone, today: Day): Day
  ensures result >= today when milestone.progress == open
{
  return heading(milestone, today)
}
```

Lean proves it as `WhenClaim.proves_sound`, and for a caller as `EveryItem.proves_call_sound`.
The example is
`targets/conformance/examples/owed_branches.bm`.

### A guarantee about the choice returned

**Status:** Decided. Built for the choices described here.

A guarantee can say which choices a function never returns, and when. A launch that is
expected late is never on track:

```bm
type Day: int
op Day: <

type State: planned | launched(on: Day)
type Launch: (day: Day, state: State)
type Work: unfinished | finished
type Status: launched | atRisk | onTrack | ready

fn planned(launch: Launch, work: Work, expected: Day): Status
  ensures result != onTrack and result != ready when launch.day < expected
{
  return if launch.day < expected {
    atRisk
  } else {
    match work {
      unfinished => onTrack
      finished => ready
    }
  }
}

fn statusFor(launch: Launch, work: Work, expected: Day, today: Day): Status
  ensures result != onTrack when launch.day < expected
  ensures result != ready when launch.day < expected
{
  return match launch.state {
    planned => planned(launch, work, expected)
    launched => if today < launch.state.on {
      planned(launch, work, expected)
    } else {
      launched
    }
  }
}

entry fn launchStatus(launch: Launch, work: Work, expected: Day, today: Day): Status {
  return statusFor(launch, work, expected, today)
}
```

`planned` shows it by its own comparison: where `launch.day < expected` holds, only the branch
that returns `atRisk` is left. `statusFor` has it from `planned`, which guarantees as much for
the same launch and day. Every path has to return a choice the guarantee allows (K5), and a
path has one where it does any of these:

- It writes one, such as `launched`, or `moved(to = day)` where the guarantee names another.
- It calls a function whose guarantee allows no choice this one refuses. That function's condition
  has to follow from the caller's, or from the branches around the call.
- It returns a local, or a fold whose start is allowed and whose turns keep to what is.
- A branch shows the value is not the choice: `if status == ready { … } else { status }`.

Where the branches rule the condition out, nothing is owed. The guarantee compares `result` with
choices named alone, with `==` and `!=`, joined by `and` and `or`. The condition is written
as it is for [a comparison](#a-comparison-under-a-condition). A guarantee that a function returns
a choice it writes itself still [restates its body](#contracts-as-expressions) (K7), as
`result == atRisk when launch.day < expected` does on `planned`.

A choice named alone is that choice, whatever its parts hold. So a guarantee can say which of two
answers a function gives and leave the number inside to the body:

```bm
type Day: int
op Day: <

type SpareDays: int
type Slack: spare(days: SpareDays) | late(days: SpareDays)

fn daysBetween(last: Day, day: Day): SpareDays
  unwraps Day, SpareDays
{
  return SpareDays(day - last)
}

fn slackFor(last: Day, day: Day): Slack
  ensures result != spare when day < last
  ensures result != late when last <= day
{
  return if day < last {
    late(days = daysBetween(day, last))
  } else {
    spare(days = daysBetween(last, day))
  }
}

entry fn launchSlack(last: Day, day: Day): Slack {
  return slackFor(last, day)
}
```

Nothing here says how many days. The subtraction could leave the range of an `int`
([Overflow](../primitives/integers#overflow)), but the comparison alone decides which answer is
given.

Not built: a part of the result, `result.status != onTrack`, and every item of a returned list.

Lean proves it as `ChoiceClaim.proves_sound`, as part of `returnRelationProved_sound`. The
called function's guarantee is a premise, `ChoiceClaim.CalleeChoices`, as it is for
[a guarantee passed on](#passing-on-a-guarantee-for-every-item). The example is
`targets/conformance/examples/launch_status.bm`.

### A comparison with a call

**Status:** Decided. Built for the calls described here.

A guarantee can compare the result with what another function gives. A task cannot be ready
before its work is done:

```bm
type Hours: int
type Day: int
op Day: <

type Task: (due: Day, left: Hours)

fn later(a: Day, b: Day): Day
  ensures result >= a
  ensures result >= b
{
  return if a < b {
    b
  } else {
    a
  }
}

fn workDone(today: Day, left: Hours): Day
  unwraps Day, Hours
{
  return Day(today + (left + 7) / 8)
}

fn ready(task: Task, today: Day): Day
  ensures result >= workDone(today, task.left)
{
  return later(task.due, workDone(today, task.left))
}

entry fn readyDay(task: Task, today: Day): Day {
  return ready(task, today)
}
```

What a function returns has the comparison where it is that call, given the same arguments, or
where it compares with something that has it. It can be saved to a local, start a loop that
keeps it, or come from a function that guarantees it. After `when`, only the branches the
[condition](#a-comparison-under-a-condition) leaves need it. Another function or another
argument is refused (K5).

The function called gives a number and is no entry point. Its arguments are parameters, parts of
them, or numbers. The call is on the right side. Not built: an amount added to it.

Lean proves it as `EveryItem.proves_call_sound`, on the same assumptions as
[comparing every item with a call](#comparing-every-item-with-a-call). The example is
`targets/conformance/examples/remaining_work.bm`.

### A guarantee for every item

**Status:** Decided. Built for the folds described here.

A guarantee can be about every item of a list, with the words a fold uses:

```bm
type Day: int
op Day: <

type Row: (heading: Day)
type Rows: list<Row>

fn later(a: Day, b: Day): Day
  ensures result >= a
  ensures result >= b
{
  return if a < b {
    b
  } else {
    a
  }
}

fn estimate(rows: Rows, day: Day): Day
  ensures result >= day
  ensures result >= row.heading for row in rows
{
  return for row in rows with latest = day {
    later(latest, row.heading)
  }
}

entry fn launchDay(rows: Rows, day: Day): Day {
  return estimate(rows, day)
}
```

`row` is a name for the guarantee alone, so it needs to be a new one, and `rows` is a
parameter or a part of one that is a list (K2). With no items there is nothing to meet.

A fold over the list establishes the guarantee when each turn's result does two things:

- It meets the guarantee for the turn's own item: `later(latest, row.heading)` is at
  least `row.heading`.
- It is at least the turn's start, so that what earlier items gained is not lost:
  `later(latest, row.heading)` is at least `latest`.

Turning the comparison around by mistake, `if row.heading < latest { … } else { latest }`,
fails the first, and returning `row.heading` alone fails the second (K5). A guarantee with
`<=` or `==` needs each turn's result to be at most, or equal to, its start.

The fold's result can be saved to a local, changed afterwards by something that keeps it,
such as `later(latest, today)`, or be the start of another fold. Every branch of an `if` or
a `match` has to establish the guarantee. The comparison is between a part of the result
and a part of the item, both numbers.

A function that calls another can
[pass the guarantee on](#passing-on-a-guarantee-for-every-item). A guarantee can also be
about [every item returned](#a-guarantee-for-every-item-returned).

Lean proves this by induction over the items (`EveryItem.proves_sound`), as part of
`returnRelationProved_sound`. The example is
`targets/conformance/examples/every_item.bm`.

### A guarantee for some items

**Status:** Decided. Built for the conditions described here.

`when` after the list says which items the guarantee is about. A launch waits only for
its own open rows:

```bm
type Day: int
op Day: <

type LaunchId: string
op LaunchId: ==

type Status: open | done
op Status: ==

type Row: (heading: Day, status: Status, launch: LaunchId)
type Rows: list<Row>
type Launch: (id: LaunchId, day: Day)

fn later(a: Day, b: Day): Day
  ensures result >= a
  ensures result >= b
{
  return if a < b {
    b
  } else {
    a
  }
}

fn estimate(rows: Rows, launch: Launch): Day
  ensures result >= row.heading for row in rows when row.status == open and row.launch == launch.id
{
  return for row in rows with latest = launch.day {
    if row.status == open and row.launch == launch.id {
      later(latest, row.heading)
    } else {
      latest
    }
  }
}

entry fn launchDay(rows: Rows, launch: Launch): Day {
  return estimate(rows, launch)
}
```

The condition joins comparisons with `and` and `or`, `and` binding tighter. Each
compares a part of the item with a part of a parameter or with a written value, or
two parts. A choice can be compared with its parts, as for a row that need not have a
launch:

```bm fragment
type Target: noLaunch | partOf(launch: LaunchId)

  ensures result >= row.heading for row in rows when row.target == partOf(launch = launch.id)
```

That is two comparisons: the row's `target` is a `partOf`, and its `launch` is
`launch.id`. A `match` arm for `noLaunch` shows the first false.

A turn may now skip its item, but only on a path whose branches show the condition
false: one side of an `and`, or both sides of an `or`. Here the `else` branch means the
row is not open or belongs to another launch, and either is enough. Every turn still has
to keep what earlier items gained. So testing `done` in place of `open` is refused, and
so is skipping rows for a reason the condition does not give (K5).

A branch says something through an `if`, with its own `and` and `or`, or a `match` on a
part of the item, and through a local that holds such a part. Skipping fewer items than
the condition allows is fine.

Not built: arithmetic in the condition, a choice or a record with parts inside another's
parts, and concluding from "not open" that a row of two statuses is `done`.

Lean proves that a refuted condition is false (`Cond.refuted_sound`,
`branchWays_sound` in `EachCondition.lean`), and that a choice's comparison is those of
its tag and parts (`taggedOf_sound`), and `EveryItem.proves_sound` uses it. The
example is `targets/conformance/examples/some_items.bm`.

### A call in a condition

**Status:** Decided. Built for the calls described here.

After `when`, a side of a comparison can be a call. A milestone waits for the ones it lists,
and a function says which those are:

```bm
type Day: int
op Day: <

type MilestoneId: string
op MilestoneId: ==

type MilestoneIds: list<MilestoneId>
type Milestone: (day: Day, waitsFor: MilestoneIds)
type Row: (id: MilestoneId, heading: Day)
type Rows: list<Row>
type Waits: yes | no
op Waits: ==

fn later(a: Day, b: Day): Day
  ensures result >= a
  ensures result >= b
{
  return if a < b {
    b
  } else {
    a
  }
}

fn waitsOn(milestone: Milestone, id: MilestoneId): Waits {
  return for other in milestone.waitsFor with waits = no {
    if other == id {
      yes
    } else {
      waits
    }
  }
}

fn afterOthers(milestone: Milestone, rows: Rows): Day
  ensures result >= row.heading for row in rows when waitsOn(milestone, row.id) == yes
{
  return for row in rows with day = milestone.day {
    if waitsOn(milestone, row.id) == yes {
      later(day, row.heading)
    } else {
      day
    }
  }
}

entry fn expectedDay(milestone: Milestone, rows: Rows): Day {
  return afterOthers(milestone, rows)
}
```

A branch that makes the same call says how it came out: the same function, given the same
parts of the item and of parameters, and the same numbers. It can be saved to a local first,
and tested with `if` or `match`. Another function or another argument says nothing about the
condition, so skipping an item for it is refused (K5). What the function does inside is not
looked at.

The function called gives a number, a text or a choice, and is no entry point. A call is a
whole side: it is not written inside a tag's parts. This works for every condition: about a
list's items, about the inputs alone, and when a caller passes a guarantee on.

A call means the value it evaluates to, and evaluation is deterministic (`answer_eq` in
`EachCondition.lean`). As for a call that a guarantee compares with, the theorem takes as a
premise that each call in the condition answers with a value of its type
(`EachCondition.ConditionAnswers`). The example is
`targets/conformance/examples/waiting_milestones.bm`.

### Comparing every item with a call

**Status:** Decided. Built for the folds described here.

The right side can be a call that reads the item. A launch goes out after the ones
before it, each at the day `ownEstimate` gives:

```bm fragment
fn estimate(rows: Rows, launches: Launches, launch: Launch, today: Day): Day
  ensures result >= ownEstimate(rows, k, today) for k in launches when k.day < launch.day
{
  return for earlier in launches with day = launch.day {
    if earlier.day < launch.day {
      later(day, ownEstimate(rows, earlier, today))
    } else {
      day
    }
  }
}
```

A turn meets it by making the same call: the same function, with the turn's item where the
guarantee has its own, and the same parameters and numbers elsewhere. The same call gives the
same value. The call can be saved to a local first, or be an argument of a helper like `later`
that keeps its value. Another function or another argument is refused (K5).

The function called gives a number and is no entry point. Its arguments are the item, a
parameter, a part of either, or a number. A caller can pass the guarantee on, given the same
arguments. Not built: a turn that compares the call's value itself instead of using a helper.

Lean proves it from evaluation being deterministic (`callMeets_sound` in `EveryItem.lean`).
The checker runs a call in a guarantee for at most 10,000 steps of depth, so the theorem takes as a
premise that each call answers within them (`EveryItem.Answers`).

### A choice established by an item

A fold over an input list can rule out a choice in its final result when
one of its items meets a condition. For example, if an existing booking for
the same item overlaps the requested window, the scan cannot return
`free`.

For each iteration, check two things. When its own item meets the
condition, the iteration must return an allowed choice. When its starting
accumulator is already an allowed choice, the iteration must keep it
allowed regardless of its own item. Neither obligation assumes the list has
a known length. An empty list has no item that can trigger the guarantee.

This uses the same `for item in list when …` clause as numeric list
guarantees. The checked result can compare choices by tag, without reading
their payloads. The initial accumulator need not be an allowed choice.

A caller can use a checked guarantee of this form to rule out a match arm
on a helper's returned choice. It must pass the same list and establish the
helper's condition for the item in question, using the arguments it passes.

### Ordering a choice's payload against every matching item

A list fold can guarantee that a numeric part of its selected choice is at
most or at least the corresponding value of every item meeting a condition.
For example, a waitlist can return a ticket whose number is no greater than
every eligible ticket. Write the result choice first in the condition,
as in `ensures result.id <= candidate.id for candidate in queue when result == promote and candidate.eligible == ready`.
A different result choice has no such part to read.

For an item meeting the condition, the turn must establish the selected
choice and the comparison for that item. Once a turn has established them,
each later turn must still return that choice and must preserve or improve
the bound. The verifier uses the same list induction as a numeric fold. The
selected choice may carry other payload fields. The proof reads the
declared field named by the guarantee and follows the value written for
that field, regardless of its position within the payload.
The initial accumulator may be another choice. This rule checks the direct
fold itself, with a single numeric field on the selected choice and an item part,
and reports K5 if establishment or preservation cannot be checked.

### Passing on a guarantee for every item

**Status:** Decided. Built for the calls described here.

A function gets the guarantee from one it calls. With `estimate` and `later` from the
last section:

```bm fragment
type Plan: (rows: Rows, launch: Launch)

fn planDay(plan: Plan, today: Day): Day
  ensures result >= row.heading for row in plan.rows when row.status == open and row.launch == plan.launch.id
{
  return later(estimate(plan.rows, plan.launch), today)
}
```

Two steps prove it:

- `estimate` guarantees it for the list it is given. Its `rows` is `plan.rows` here, and
  its `launch.id` is `plan.launch.id`.
- `later` returns at least its first argument, so what `estimate` gained is kept.

The call can be returned as it is, saved to a local, be an argument at any depth, or start
a fold. The function called may guarantee more: `==` or `>` where the caller needs `>=`, or
the guarantee for every item where the caller needs it for some. A condition of its own
has to follow from the caller's. Guaranteeing less is refused (K5), and so is passing
another list or another launch.

An argument for the list is a parameter or a part of one. One that the condition reads is
that too, or a written value. Not built: a record written in the call,
`estimate(rows, (id = id, day = day))`, or a comparison with an amount added.

As with [helper guarantees](#transporting-a-checked-helper-guarantee), Lean proves the
step from the called function's guarantee to the caller's (`Cond.within_sound`,
`EveryItem.covers_sound`). That the guarantee holds of the call itself is a premise,
`EveryItem.CalleeItems`.

### A guarantee for every item returned

**Status:** Decided. Built for the lists described here.

A function that builds a list can say something of every item in it, by going over `result`:

```bm
import std.lists { appendItem }

type Day: int
op Day: <

type Status: open | done
op Status: ==

type Milestone: (day: Day, status: Status)
type Milestones: list<Milestone>
type Row: (milestone: Milestone, heading: Day)
type Rows: list<Row>

fn (items: Rows) append(item: Row): Rows {
  return appendItem(items, item)
}

fn later(a: Day, b: Day): Day
  ensures result >= a
  ensures result >= b
{
  return if a < b {
    b
  } else {
    a
  }
}

fn heading(milestone: Milestone, today: Day): Day
  ensures result >= milestone.day
  ensures result >= today when milestone.status == open
{
  return match milestone.status {
    open => later(milestone.day, today)
    done => milestone.day
  }
}

fn headings(milestones: Milestones, today: Day): Rows
  ensures row.heading >= row.milestone.day for row in result
  ensures row.heading >= today for row in result when row.milestone.status == open
{
  return for milestone in milestones with rows = [] {
    rows.append((milestone = milestone, heading = heading(milestone, today)))
  }
}

entry fn lastDay(milestones: Milestones, today: Day): Day {
  return for row in headings(milestones, today) with day = today {
    if row.milestone.status == open {
      later(day, row.heading)
    } else {
      later(day, row.milestone.day)
    }
  }
}
```

A list has the guarantee where each item put in it does. These have it:

- `[]`, which has no items, and a list written out when each item meets the guarantee.
- A list that has it, with an item that meets it appended.
- A fold whose start has it and whose turns keep it. A turn may add an item, add none, or
  start again from another list that has it.
- What a called function returns, where that function guarantees as much.
- A local that holds one of these, and an `if` or a `match` where each branch gives one.

An item written as a record is read by its parts. In `headings`, `row.heading` is
`heading(milestone, today)` and `row.milestone.status` is `milestone.status`, so the second
guarantee asks for `heading(milestone, today) >= today` where `milestone.status == open`. That
is [what `heading` guarantees](#a-comparison-under-a-condition). A branch around the item
counts too: with `if milestone.status == open { rows.append(…) } else { rows }`, every row
returned has `row.heading >= today`, with no condition to write.
Adding an item that does not meet the guarantee is refused, and so is starting from a list
that nothing is known of (K5).

The item's part is compared with another part of the item, a part of a parameter or a call,
all numbers, and the condition is written as it is for
[some items](#a-guarantee-for-some-items). `result` has to be the list itself (K2).

Not built: a list that is a part of the result, a value saved to a local before it is put in
the record when only a condition or a call shows the comparison, and using the guarantee of
each item in a fold over the list a function returned. A guarantee says nothing of which items
there are, so a function that returns `[]` meets every one.

Lean proves it as `ReturnedItems.proves_sound`, as part of `returnRelationProved_sound`. A called
function's guarantee is a premise, `ReturnedItems.CalleeReturns`, as it is when
[passing one on](#passing-on-a-guarantee-for-every-item). The example is
`targets/conformance/examples/returned_items.bm`.

### Comparing a part of the result

A guarantee can compare a part of the result, `result.lastDay`, at any depth. The proof
looks at the value written for that part:

```bm
type Day: int
op Day: <

type Window: (startBy: Day, lastDay: Day)

fn later(a: Day, b: Day): Day
  ensures result >= a
{
  return if a < b {
    b
  } else {
    a
  }
}

fn windowOf(start: Day, due: Day, today: Day): Window
  ensures result.lastDay >= due
{
  return (startBy = start, lastDay = later(due, today))
}

entry fn days(start: Day, due: Day, today: Day): Day {
  let window: Window = windowOf(start, due, today)
  return later(window.startBy, window.lastDay)
}
```

Here it proves the comparison of `later(due, today)`, as if that were the whole result.
Everything a whole result can go through, a part can: each branch of an `if` or a
`match`, a local value, and a fold whose turns give a record. A turn that reads the
part it was given knows the comparison of it.

A caller can use such a guarantee as it uses one about the whole result:

```bm
fn end(start: Day, due: Day, today: Day): Day
  ensures result >= due
{
  let window: Window = windowOf(start, due, today)
  return window.lastDay
}
```

So can a function that returns the other's record, `return windowOf(start, due, today)`,
and one that passes it on as an argument to a helper that compares with its part.

`targets/conformance/examples/part_bounds.bm` is the example.

### Transporting a checked helper guarantee

A helper's guarantee speaks about its own input and result. When the
caller has established the requirements, the proof follows the actual
evaluated argument back to its local path, including any field named by
the clause. It then derives the comparison about the caller's binding.
The modular premise concerns the checked guarantee in the callee's
parameter environment.

### Comparing with a shifted input

A comparison with an input path plus or minus a known integer can use
the same ordering proof. Over integers, `quantity < stock.available`
establishes `quantity <= stock.available - 1`. A non-strict ordering
does not establish that one-unit gap. The shift can also be a parameter
whose requires clauses fix it to one integer. The arithmetic in the clause is
mathematical, so it does not execute a machine subtraction.

### Comparing with an input that has a range

For an upper guarantee, use the smallest possible shift on its right.
For a lower guarantee, use the largest possible shift. Subtraction
reverses the shift's endpoints. Equality and inequality still require a
single known shift in this check.

For example, `quantity < stock.available` and `reserved <= 1` suffice
to return `quantity` with `ensures result <= stock.available - reserved`.
If `reserved` can be two, one unit of slack does not suffice. An `if`
guard can narrow the range for its own return path. Every path must
prove the guarantee using its own bounds and the original inputs.

### Using an arithmetic guarantee at a call

A checked guarantee can give the caller an ordinary comparison.
For example, `ensures result <= stock.available - 1` establishes
`result < stock.available`. If the shift is a parameter with a known
range, use the endpoint that makes the helper's guarantee weakest.
For an upper guarantee that is the largest shift. For a lower
guarantee it is the smallest shift.

The helper's requirements must hold before the caller can use the
comparison. It follows a local binding or alias and can also be used
when the helper call appears directly as an argument.

### Composing numeric gaps

A checked helper can tell its caller how far its result is below or
above an input. For example, `ensures result + 1 == amount` supplies
a gap of one from the result to the original amount. Two successive
calls with this guarantee supply a gap of two from the second result
to the original amount. Local aliases preserve the endpoints.

An ordering guard also has a gap: a strict integer comparison
supplies one, and a non-strict comparison supplies zero. The verifier
adds gaps only along a chain that connects the relevant paths. It must
still verify every helper's requirements. A gap of one cannot prove
a guarantee that needs two.

### Nested helper calls

A direct argument call supplies its checked facts to the enclosing call.
Each call must meet its own requirements, starting with the innermost
call. If an enclosing helper compares its result with a numeric
argument returned by another helper, the verifier composes the two
comparisons back to the original input. This gives
`return step(step(amount))` the same two-unit guarantee as naming the
first result and then passing that local to the second call.

## Preserving uniqueness by key

**Status:** Decided. Built for the count-based predicate and the list
updates below. Lean proves the append and sublist rules for any list length.

A list is unique by a key when two different positions cannot hold rows
with the same key. Equal rows at different positions count as duplicates.

Appending one row preserves uniqueness when its key differs from every
key already in the list. A caller can establish freshness from a checked
decision guarantee that rules out its selected tag whenever an input row
has that key.

Taking a sublist preserves uniqueness. A fold that starts empty and either
drops the current row or appends it once to its accumulator produces a
sublist. Each occurrence in the output must account for a different
occurrence in the input. Membership alone cannot establish this rule.

Write the guarantee as `ensures exclusiveCustody(result) == safe when exclusiveCustody(loans) == safe`.
The verifier checks the same predicate on the input and the result. For an
append, it reads the key from the appended record and uses the selected
branch's checked callee guarantee. A guarantee about a different key
does not establish freshness.

A pure call in a contract can compute a fold. The evaluator uses the same
ordered list or range cursor as source evaluation. Each turn evaluates the
body with the current item and accumulator bound. The evaluation limit
bounds the depth of each turn. The cursor advances until it is exhausted.

For the count-based form, the verifier can read a two-level scan as a
uniqueness predicate. The inner fold starts at zero and advances to one and
then many only on key equality. The outer fold scans every row's key,
remembers any many verdict, and otherwise preserves its verdict. The rule
checks both fold bodies, the integer key projections, and the chosen tags.
The rule recognizes direct list parameters, counter and predicate folds of
the forms above, and either a filter or a match on a bound decision. In the
match, the selected branch appends a record with a key from an input path
and the other branches return the original list.

## Preserving pairwise compatibility

**Status:** Decided. Built for the prefix audit, availability fold, and
list updates below. The rules apply at every list length.

A list satisfies a pairwise relation when every row is compatible with
every row after it. The relation may compare fields of both rows. For
example, two bookings are compatible when they refer to different items
or their half-open windows do not overlap.

Removing occurrences from a compatible list preserves the relation.
Appending one row preserves it when every existing row is compatible
with the appended row. Successive updates can use the previous
update's proven compatibility as their starting fact.

The verifier reads a prefix audit with a successful choice carrying the
list seen so far. A failed audit stays failed. At each turn the successful
arm calls a compatibility scan on its prefix and the new row. The scan
walks the list, calling the same two-row comparison with the earlier row
first. It retains a failed verdict once reached. The audit appends the
new row only when that scan accepts it.

Write a preservation contract as a comparison with the audit's success
tag on the input and output. The verifier recognizes a sublist fold or an
append whose decision scans the original list against the actual row
being appended. The same guarantee can follow a local, a record field, or
a call to one of these checked helpers. All possible branches must supply
the guarantee. As with other expression proofs, the soundness theorem
takes the predicate calls to answer within the evaluator's limit.

## Preserving disjoint keys across two lists

**Status:** Decided. The verifier recognizes the audits and source edits
described below.

Two lists are disjoint by key when no key occurs in both. Keys may occur
more than once within either list. Removing occurrences from either list
preserves disjointness. Appending to one list preserves it when the
appended key is absent from the other list.

Moving a row across lists is also safe when the result removes every
occurrence of its key from the list it came from. The comparison uses the
key of the row actually appended and the key actually removed. The
operations may occur in either order within one returned value. Each path
that can return the value must establish the same disjointness guarantee.

When changing a row and retaining its key, the other list can remove that
same key. The source verifier uses this explicit removal to settle the
append, including when an earlier step in the same branch added the
replacement.

The rules track keys and allow either list to have any length. They make
no claims about non-key fields, the number of times a key occurs within
one list, or which row the application selects.

The verifier can prove `ensures kept.id != id for kept in result` for an
integer-key filter that starts empty, skips a row exactly when its key
equals the input key, and otherwise appends that same row. It checks the
comparison field, the key argument, and both branches of the fold. The
rule also applies when several input rows share the removed key.

For a cross-list audit, scan one list and look up each row's key in the
other list. A lookup starts at the missing tag, changes to the present tag
on key equality, and retains its state otherwise. The audit remembers any
hit. A successful audit therefore rules out every shared key.

Write the contract as a comparison with the audit's success tag on two
input list paths and on the two result list paths. The lists can be fields
of records. The checker tracks an original list through local bindings, a
recognized keyed filter, or a helper whose selected match arm appends the
specified row. The other arms must return the helper's original list.
List and key arguments to those helpers are paths. At each return it
checks both resulting summaries together. A possible append counts as an
append, so a branch that declines an append can return its original
list. As with other comparison-call proofs, the soundness theorem takes
both audit calls to answer within the evaluator's limit.

### Carrying an audit through a fold

An audit can follow list fields of a fold's accumulator. The initial
accumulator must satisfy the audit. Each turn must return fields that
still satisfy it. When a turn calls a helper, the input fields used by
the helper's checked guarantee must be the fields that already satisfy
the audit. The verifier follows the corresponding output fields through
local names and returned records. A turn may also return the incoming
fields unchanged. Both sides of a branch must preserve the audit.

### Proving progress through a fold

For a fold that repeats work until a state is finished, a proof can measure
the amount of work left by a natural number. The initial measure must
fit the number of iterations. Each turn must finish the work or strictly
decrease that measure. Once finished, all later turns must keep it finished.
A state with zero work left must be finished. With these facts, Lean proves
that the final state is finished.

A recognized integer-key filter strictly shortens its input when an input
row has the compared key. If the key is absent, the same filter can leave
the input unchanged. For a promotion batch, the selected key must therefore
come from the current queue before its removal can justify progress.
These are facts about source evaluation. An exhaustion postcondition also
needs a proof that the batch enters its finished state only when no work
remains.

A choice fold can establish where its selected key came from. Start with
a tag that carries no key. On each turn, copy the key from that turn's
input row, keep the accumulator, or copy the key already held by the
accumulator. Check every return branch. If the final choice has a key
field, some row from the input list had that key, even if several rows
share it. This fact does not require any assumption about which row the
selection conditions prefer.

When a selection copies several fields, check that they all come from
the same row. A turn can copy them from the current row only when its
branch conditions establish the row's eligibility. A turn that retains
the previous selection must copy all the same fields. It cannot combine
the current row's key with the previous row's data. The selected tag
then carries the fields of an eligible row, even if keys repeat.

For a queue-draining fold, an inactive state must keep the calendar it
already has. An active turn that finds no selectable row may mark that
same calendar as finished. A successful turn must carry forward the
updated calendar and remain active. The proof must check the value each
branch returns. A phase tag alone is not evidence that a queue has been
drained.

A list drain can write its stopping condition as a guarantee on the
returned list. The fold starts with its input list and gets one turn per
input row. On every turn it runs the same selector on the current list.
The missing choice returns the list unchanged. The selected choice must
erase the key it selected from that same list. The selector must return
the missing choice on an empty list, and its selected key must come from
a row it visited. The verifier checks the selector and the erasure from
their source bodies before using the fold's iteration budget.

A ranked fold can keep its queue in a record field. To inspect that
field, follow the fields written in a returned record. If the record
copies an existing value, follow the remaining path in the copied
value. The same rule lets the verifier compare a fold's input list with
the queue stored in its initial accumulator.

A fold with an active and a finished phase can use its waiting queue
as the rank. When the selector misses, the step may mark the batch
finished if it preserves the selector's inputs. A finished step
returns the same batch. When the selector finds a row, the step
keeps the active phase and removes the selected key using a checked
helper. The selector reads the current queue and other current batch
fields, together with the same context on every step. At the end the
selector must miss, either because it missed before or because the
original queue supplied enough steps to empty it.

A removal may read its key from an immutable record prepared for the
transfer. Follow copied fields backwards through local bindings and
check that the key still comes from the selector's payload.

A record can return data derived from another field. When a guarantee
compares a returned field with a pure helper call, the verifier can
check that the field was written by that same helper with the same
arguments. An argument can read an input directly or a field copied
into the returned record. Immutable local bindings must preserve the
function's input names.

An integer-key removal preserves the original rows in order, excluding
exactly the rows matching the key it read. A checked conditional append
either preserves the original list or appends the entire row it received.
Keep these exact list effects available to proofs that need to establish
preservation of a row's fields and position.

Rows retained by every turn of a fold are retained by the whole fold.
For an append-only list field, the original rows are a prefix of the
final list. Follow that field through copied records, immutable
bindings, and helpers that preserve the prefix.

A function can filter a list by one input key and then pass the result
to a fold that retains its input as a prefix. For each original row
whose key differs from the filter key, the exact filter keeps that row
and the fold retains it. A lookup on the final list can therefore find
that row's key.

The ranked drain also records the exact sequence of keyed filters on
its queue. A turn that copies its queue contributes no filter. A
successful turn contributes the filter whose key comes from its
selector. Applying that sequence to the original queue gives the
final queue, preserving the fields and order of every surviving row.

A conditional append has two outcomes. When a proof establishes
that the exact decision expression evaluates to the append tag,
the original list gains the exact row used by that branch. This
fact distinguishes an actual transfer from a helper that could
leave the list alone.

A transfer has one identity from source row to report. A successful
turn appends the entire selected row to the destination and removes
its key from the source. A turn without a transfer copies both lists.
A fold of these turns preserves the initial destination prefix, and
replaying the transferred keys on the initial source list yields
the same source remainder in the same order.

A report that reads the keys of the newly confirmed suffix exposes
the same ordered keys that the transfer fold removed. The report
therefore determines a stable filter of the original waiting list.
Each surviving row retains all of its fields.

A ranked drain can certify a paired transfer when its successful turn
appends the very row carried by the selector and removes its key from
the waiting list. The selector's row payload must come from that
waiting list. Both lists must be copied on turns that move no row.
The first certificate handles a direct append of the carried row.

A conditional append can also supply a paired transfer. The selector
must establish the decision's successful tag for the same destination
list and the same row. The append helper must test that decision and
append the original row on that tag. A decision about a different row
or a different list cannot establish the transfer.

An ordered choice fold can compare a numeric field inside a record
carried by its selected tag. For example, when it carries the whole
chosen ticket, the bound can use that ticket's ID. Both the tag guard
and the complete payload path determine the comparison.

The promotion report's suffix fold can be checked independently of the
transfer fold. It counts the old confirmed rows, skips that many of the
new confirmed rows, then appends the key of each remaining row in order.
The count uses unbounded integer arithmetic. The verifier follows the
actual source bindings and fields used by both folds.

A replay can remove the keys in a returned report by folding the
checked keyed filter over those keys. Its result is the stable
filter of the original list by all reported keys.

A function can guarantee that a returned waiting list equals the
original waiting list with the reported keys removed. The checker
follows the prepared calendar into the promotion fold, verifies the
ordered report against the newly confirmed suffix, and checks that
the claim replays those same keys on the original waiting list.
Preparing the calendar must preserve that original waiting list.

A reschedule can pass a prepared calendar and a release decision to a
pure finalization step. The branch that releases time can guarantee that
replaying its promotion report on the prepared queue gives the returned
queue. The branch that keeps time can guarantee that it copies the
prepared queue and returns no promoted keys. The verifier must follow
the actual match selector, the argument passed into the promotion, and
the fields in the returned batch.

A guarantee guarded by a result tag can compare the whole returned choice
with a pure helper. A selected arm can establish this equality by
repeating the helper's chain of calls and copying the same fields into
the same choice. The verifier follows the parameter and local binding
used by each argument. A binding used to select an arm cannot change what
the chain reads. Every arm that returns the guarded tag must establish
the equality.

A reschedule uses this to check that an accepted result comes from
finalizing the calendar and release decision produced by the move. The
batch returned by finalization supplies the calendar and promotion report
of the accepted result.

A result record can carry the tag that selects a field guarantee. On
each return path, read the actual tag written in that field. Where it
matches the guard, the returned field can be checked against a pure call
on the original parameters. Local bindings along the path must preserve
the names the call reads.

For a prepared move, the accepted branch filters the original waiting
list by the moving booking's ID. The filter keeps every other row, with
all its fields and in its original order.
