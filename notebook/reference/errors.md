# Errors

**Status:** Decided

Buttermilk is written by agents first and people second. Every error is written
for both: an agent can act on it without reading anything else, and a person can
read it at a glance.

## What an error holds

Each error is typed data with four parts:

| Part     | Holds                                   | Example                |
| -------- | --------------------------------------- | ---------------------- |
| ID       | A stable identifier, never reused       | `P3`                   |
| Position | The line and column, counted from 1     | `1:14`                 |
| Found    | What is at that position, or the character in it that is wrong | `` `int` ``, end of file, `` `é` in `Célsius` `` |
| Fix      | What to write instead, or the rule to follow when no single text fits | `type Celsius: int`, a name with only ASCII letters and digits |

A message names a type without an article, `` `x` has type `Meters` ``, never "a
`Meters`": whether a name takes "a" or "an" depends on how it is said, which its
letters do not tell.

The ID is the error's name: its message may be reworded, but its ID never
changes. Each ID links to the rule it comes from in this notebook.

The position is where the word starts, even when one character in it is wrong;
the found part names that character.

A fix is literal text where there is one right answer. Where there is not, such
as a refused type name, the fix states the rule rather than guessing a name:

```
error[T3]: `é` is not an ASCII letter or digit
  at 1:6
  found: `é` in `Célsius`
  write: a name with only ASCII letters and digits
```

## How an error is printed

As text:

```
error[P3]: expected `:` after the type's name
  at 1:14
  found: `int`
  write: type Celsius: int
```

Text is the only format for now. Because each error is typed data, another
format, such as JSON, is a new way of printing it, not a change to the errors.

## IDs

| Prefix | Errors from      | Rules                              |
| ------ | ---------------- | ---------------------------------- |
| `P`    | Reading the text | [Reading errors](#reading-errors)  |
| `T`    | Types            | [Types](./types#rules)             |
| `V`    | Values           | [Values](./values#rules)           |
| `O`    | Operations       | [Operations](./operations#rules)   |
| `M`    | `main`           | [Dependencies and effects](./effects#rules) |
| `N`    | File names       | [Files](./files#rules)             |
| `C`    | Contracts        | [Contracts](./contracts#rules)     |
| `K`    | Verification     | [Verification](./verification#rules) |
| `F`    | Functions        | [Functions](./functions#rules)     |
| `B`    | The boundary: platform types, `any` and `unit` | [Platform types](./platform-types#rules), [Contracts](./contracts#rules) |
| `U`    | Unused           | [Unused](./effects#unused), [Conversions](./conversions#rules) |
| `W`    | Unwrapping and conversions | [Conversions](./conversions#rules) |
| `X`    | Tests            | [Tests](./tests#errors)            |

### Reading errors

| ID  | Error                                                     | Write                          |
| --- | --------------------------------------------------------- | ------------------------------ |
| P1  | Expected `type`, `let`, `op`, `fn` or `contract`          | `type Celsius: int`             |
| P2  | Expected a name after `type`, `let`, `op`, `fn` or `contract` | `type Celsius: int`         |
| P3  | Expected `:` after the name                               | `type Celsius: int`             |
| P4  | Expected what follows `:`: what a type is stored as, or a value's type | `type Celsius: int`, `let room: Celsius = 25` |
| P5  | Expected `=` after a value's type                         | `let room: Celsius = 25`       |
| P6  | Expected a value, or a number after `-`                   | `25`, `-1`, `on`, `(x = 0, y = 0)` |
| P7  | Expected a part's name                                    | `(x: Meters)`, `(x = 0)`       |
| P8  | Expected `:` or `=` after a part's name, or its type      | `x: Meters`, `x = 0`           |
| P9  | Expected `,` or `)` after a part                          | `(x: Meters, y: Meters)`       |
| P10 | Expected a choice after `\|`                              | `on \| off`                    |
| P11 | A keyword used as a name                                  | a name that is not a keyword   |
| P12 | Expected an operation: `+`, `-`, `*`, `/`, a comparison, `count`, `first` or `append` | `op Meters: +, -`              |
| P13 | Expected a parameter's name                               | `op Point: + (p, q) = …`       |
| P14 | Expected `,` or `)` in an operation's parameters          | `(p, q)`                       |
| P15 | Expected `=` after an operation's parameters              | `(p, q) = …`                   |
| P16 | Expected a part's name after `.`                          | `p.x`                          |
| P17 | Expected `()` after a function's name                     | `fn main()`                    |
| P18 | Expected `{`, a contract, `,` or `}` in a function's needs | `needs { Console }`           |
| P19 | Expected `{` to start a function's body                   | `fn main(): ExitCode { … }`    |
| P20 | Expected a step: `let`, a call, or `return`               | `Console.print(a)`             |
| P21 | Expected `.`, an operation, `(` or `)` in a call          | `Console.print(a)`             |
| P22 | Expected `}` after `return` and its value                 | `return 0 }`                   |
| P23 | Expected `{`, then `in`, `out`, `fn` or `}`, in a platform | `platform Console { fn print(value: any): unit }` |
| P24 | A `\` that starts no escape in a text literal            | `\"`, `\\`, `\n` or `\t`         |
| P25 | A text literal with no closing `"` on its line            | `"hello"`                      |
| P26 | Expected `in`, `out` or `in out`, then `type`, in a platform | `in type Request: (…)`     |
| P27 | Expected `,` or `)` after a value in a call               | `twice(a)`                     |
| P28 | Expected `let` or a call to an entry point in a test      | `handle(…)`                    |
| P31 | Malformed, repeated or misplaced function clause | `requires stock > 0 ensures result >= 0` |
| P37 | Malformed `promises` or `assumes`, or a promise after an assumption | `assumes "…"` |
| P38 | `promises` or `assumes` on a function, not a platform's operation | `ensures result >= 0` |
| P39 | `unwraps` after `requires` or `ensures` | `unwraps Minute` before `requires minute < 59` |
| P40 | Parentheses around something other than one operation, or a condition's comparisons joined by `and` or `or`; or not closed after it | `(a + b) / c`, `(a < b or b < c) and c < d` |

## Reading stops at the first error

The parser stops at the first reading error and reports only that one. It does
not recover and read on, so a file that cannot be read has no AST.

**Deferred:** recovering after a reading error, so that one run reports every
reading error and the AST holds the broken parts as error nodes.

## In Lean

An error is the data in
[`lean/Buttermilk/Error.lean`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/Buttermilk/Error.lean):

<<< lean:lean/Buttermilk/Error.lean#error

Printing it as text is one function, `Error.render`. Another format would be
another function over the same data.

## Counterexamples and incomplete proofs

**Status** Decided. Keep the stable K5 identifier for a guarantee that
fails verification. Say “counterexample” only when the input satisfies
the requirements, the guard holds, and the comparison evaluates to false.
Print that input and the returned value. A missing answer, an unsupported
domain or an evaluation limit leaves the guarantee unproved. Keep those
messages distinct so the developer can tell which evidence is available.
