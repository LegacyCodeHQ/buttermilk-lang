# Functions

**Status:** Decided

A function takes values and works out a value from them. Most are pure: given the
same values, a function always gives the same result, and does nothing else. Only
an entry point may have side effects, through the contracts it needs
([Contracts](./contracts)). This is functional core, imperative shell, enforced by
the language.

## Entry points

An entry point is a function called from outside Buttermilk: by the operating
system, as `main` is, or by a framework, as an HTTP handler is. `entry` marks
every one, `main` included:

```bm
entry fn main(): ExitCode needs { Console } {
  Console.print(height)
  return 0
}

entry fn hello(): Response {
  return (status = 200, body = "hello")
}
```

- Nothing in Buttermilk calls an entry point, so it is used because it is one:
  the unused rule starts from every `entry` function ([Unused](./effects#unused)).
- An entry point may have `needs`, and call the contracts it needs. No other
  function may.
- An entry point may take no parameters: what it works out may depend on its
  contracts. Its parameters come from outside, such as a request
  ([Platform types](./platform-types)). It declares only those it uses.
- `main` is the entry point that returns the program's exit code. It must be
  `entry`, and takes at most one parameter (M14); a program has at most one (M2),
  and need not have one ([`main`](./effects#main)).

## Functions

```bm
entry fn handle(request: Request): Response {
  return echo(request.body)
}

fn echo(body: Body): Response {
  let status: Status = 200
  return (status = status, body = body)
}
```

| Part | Is |
| ---- | -- |
| `fn echo` | `fn`, then the function's name, a value's name (V1) |
| `(body: Body)` | Its parameters, each `name: Type`, as a contract operation's |
| `: Response` | What it returns: a declared type |
| `{ … }` | Its body: `let` steps, then `return`, as in `main` |

- A function other than an entry point takes at least one parameter (F1). With
  none, it always gives the same value, so it is a value: `let hello: Body =
  "hello"`.
- Each parameter's type, and the result's, is a declared type (F3): not a
  primitive, `any` or `unit`.
- A parameter the body never reads is an error, and the fix is to remove it
  (U11). `_` is for an `op`'s parameters only, whose shape is fixed; a function's
  are chosen by whoever writes it.

A pure function can state a precondition for its caller and a postcondition
for its result. See [Verification](./verification) for the rules.

## Calls

```bm
let reply: Response = echo(request.body)
```

- A call is a value. It goes anywhere a value of its result's type does: in a
  `let`, in a `return`, as a part, as another call's argument.
- It gives one value for each parameter, in order, each fitting its parameter's
  type (F6).
- Arguments follow the usual [left-to-right evaluation order](./values#evaluation-order).
  The function's body starts after all arguments have their values.
- Any value can be an argument: a name, a part, a literal, a sum, a call. A
  literal takes the parameter's type, as in `let a: Meters = 3`. A contract call
  takes only names and parts (M9), since its values leave Buttermilk.
- No function calls itself, directly or through others (O8): every call
  finishes. Recursion waits for a way to stop it, such as `if` or `match`.

## Rules

| ID  | Rule |
| --- | ---- |
| F1  | A function other than an entry point takes at least one parameter |
| F2  | A function names each parameter once |
| F3  | A parameter's type and a function's result are declared types |
| F4  | Only an entry point has `needs` |
| F5  | A call names a declared function |
| F6  | A call gives one value for each parameter, each fitting its type |
| F7  | No two functions, nor a function and a value, have the same name. A second `main` is M2's alone |
| M14 | `main` is an entry point that takes at most one parameter |
| U10 | A function is an entry point, or something calls it |
| U11 | A function's parameter is read by its body |

M1, "the only function is `main`", is gone. Every rule of `main`'s body now holds
for any function's: a value used only after it is declared (M10), each declared
once (M11), each need used (M7). A function calling itself is O8's loop.

## In each target

| Buttermilk | TypeScript | Go | Java |
| ---------- | ---------- | -- | ---- |
| `fn echo(body: Body): Response` | `function echo(body: Body): Response` | `func echo(body Body) Response` | `static Response echo(Body body)`, in `Main` |
| `echo(request.body)` | `echo(request.body)` | `echo(request.body)` | `echo(…)`, or `Main.echo(…)` in an operation |

Each target writes every entry point, `main` included, and a placeholder in
`agent/` where the agent wires it to its platform ([Targets](../targets/)).

## A type's functions

**Status:** Decided

A domain type can have functions of its own, declared Go style, with the value
they belong to named before the function's name:

```bm unread
type Cents: int
op Cents: +, -

type Currency: string

type Money: (amount: Cents, currency: Currency)
op Money: + (a, b) = (amount = a.amount + b.amount, currency = a.currency)

fn (money: Money) doubled(): Money {
  return money + money
}

fn (money: Money) withTip(tip: Cents): Money {
  return (amount = money.amount + tip, currency = money.currency)
}

let price: Money = (amount = 500, currency = "EUR")
let total: Money = price.doubled().withTip(50)
```

- **Called with a dot and `()`:** `price.doubled()`. A dot with no `()` is a part,
  `price.amount`, and a call with no dot, `twice(a)`, is a plain function. Calling
  by the value's type instead, `count(names)` for one type and `count(bag)` for
  another, was refused: with type parameters, which function is meant gets hard to
  tell, and so do the errors.
- **Told from a platform's call by its first letter:** `Users.find(7)`, a capital,
  asks a platform; `price.doubled()`, lowercase, calls a value's function. The
  naming rules already make platforms capitalised (T3) and values not (V1), as
  Haskell tells constructors from variables, so the reader, and an editor reading
  without knowing what is declared, can tell them apart.
- **Declared in the type's own file only,** as in Go: everything a type can do is
  in one place. Importing the type brings its functions, as it brings `+`
  ([Imports](./imports)).
- **No function shares a name with a part:** `price.amount` and `price.amount()`
  would mean two things.
- **Pure:** no `needs`, no platform calls. A type is a domain object; what comes
  from outside, such as an exchange rate, is passed in by an entry point:
  `price.inDollars(rate)`.
- **Never an entry point:** what a platform calls is an entry point, and it
  reaches a type's functions through it.
- **Its value is its input:** `money` in `fn (money: Money) doubled()`, as `self`
  is in Python, written before the name. So `doubled()` takes something, and F1
  holds.
- **Only the program's own types,** not platform types: domain logic belongs on
  domain types, after the agent's conversions.
- **Used, as any function is (U10),** and not recursive for now: recursion comes
  with `count` ([Imports and the standard library](./imports)).

| Buttermilk | TypeScript | Go | Java |
| ---------- | ---------- | -- | ---- |
| `fn (money: Money) doubled(): Money` | `doubled(money: Money): Money`, in `const Money = { … }` | `func (money Money) Doubled() Money` | `Money doubled()`, in `record Money`, with `final Money money = this;` |
| `price.doubled().withTip(50)` | `Money.withTip(Money.doubled(price), 50)` | `Price.Doubled().WithTip(50)` | `price.doubled().withTip(new Cents(50))` |

TypeScript's types are plain data here, as is idiomatic for data in TypeScript, and
a type's functions are grouped in a companion object with the type's own name,
`Money.doubled(price)`: TypeScript keeps a type's name and a value's apart, so a
type and its companion share one. Classes were considered: they would wrap stored
types, a branded number today, in an object. Go and Java write
it as a method of the type; one named like a method the type already has, `plus`,
or Java's `value`, gets `_` after it. In the IR it is a function named
`Money.doubled`, with `"method": true`, and a call gives the value it is called on
first.

| ID | Rule |
| -- | ---- |
| F8 | A type's function belongs to the program's own type, not a platform's or a built-in |
| F9 | A type's function is not an entry point |
| F10 | A type's function does not share a name with one of its type's parts |
| F11 | A call with a dot names a function of the value's type |
| F12 | A type's function is called on a value whose type is known: a name, a part of one, or a call |

## Not decided yet

- Recursion, once there is a way to stop it.
- Functions as values.
