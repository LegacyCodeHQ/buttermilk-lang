# Editors

**Status:** Decided

`buttermilk lsp` is a language server: editors such as Zed and VS Code start it and
ask it about a file as it is being written. It is part of the `buttermilk` command,
so everything it says comes from the language as Lean specifies it, not from the
editor.

The server uses file URIs to find imports on disk. A Windows URI such as
`file:///C:/work/example.bm` refers to `C:\work\example.bm`, and imports
use the editor's unsaved text when the imported file is open.

| Feature          | Gives                                                          |
| ---------------- | -------------------------------------------------------------- |
| Errors           | Every error `buttermilk check` finds, where it is, with its fix |
| Formatting       | The text in the [layout](./formatting), as `buttermilk fmt` writes it |
| Highlight        | Every use of the name under the cursor, and its declaration; in text, the escape under the cursor, `\n` |
| Go to definition | The declaration of the name under the cursor                   |
| Go to type definition | The declaration of the type of what is under the cursor, when the file declares it |
| References       | Every use of the name under the cursor, and its declaration    |
| Rename           | The name under the cursor changed at its declaration and every use |
| Hover            | The type of what is under the cursor, and the line that declares it |

## Names and what they refer to

A use refers to a declaration by the rules the checker applies, so the server
never finds a declaration the checker would not:

| A name written as        | Refers to                                                 |
| ------------------------ | --------------------------------------------------------- |
| A type, anywhere         | The first `type` declared with that name                  |
| A name alone where a value of a type with choices is expected | That type's choice with that tag, when it has one, even if a value has the name |
| A value's head, `total` or `p` in `p.x` | A parameter of the `op` it is in, or a value `main` declared before it, or else a value declared with `let` |
| A tag with parts, `circle(radius = 5)` | The choice of the expected type with that tag    |
| A part in a value, `x` in `(x = 0)` or `p.x` | The part of that name declared in the type the value has |
| An operation, `+` in `a + b` | The first `op` line that declares that operation for the type expected there |
| A platform, `Console` in a need or a call | The first `platform` declared with that name |
| A call's operation, `print` in `Console.print` | That platform's operation of that name |
| The subject of `requires`, `stock` in `requires stock > 0` | The function's parameter of that name |

A declaration refers to itself. A primitive (`int`) is declared by no line in the
file: it refers to the language's own declaration of it, so every use of `int`
highlights the others, but there is no line to go to and it is not renamed. A platform's type, such as `ExitCode`,
is the program's own, and goes to its line in the platform. A number, and a name the checker does
not resolve, such as a misspelled one, refer to nothing. An operation is not renamed: its symbol
is the language's.

## Hover

Hovering shows the type of what is under the cursor, by the rules the checker
applies:

| Under the cursor                         | Shows                                     |
| ---------------------------------------- | ----------------------------------------- |
| A number, `0` in `return 0`              | Its type, the one expected there: `0: ExitCode` |
| Text, `"hi"` in `let a: Body = "hi"`     | Its type, the one expected there: `"hi": Body` |
| A value, a parameter or a part           | Its type, `total: Meters`, and the line that declares it |
| A tag, `dot`                             | The type it is a choice of, `dot: Shape`, and the line that declares it |
| A type or platform the file declares     | The line that declares it                 |
| A call's operation, `print`              | Its line in the platform: `fn print(value: any): unit` |
| An operation, `+`                        | The `op` line that declares it            |
| A function, where called                 | Its line, and its contract on the lines after: `requires stock > 0`, `ensures result >= 0` |
| `result` in `ensures`, a clause's bound   | Its type: the function's result type, or the parameter's |
| A primitive                              | What the language says it is: `int` is a primitive, a signed 32-bit integer |

An escape in text, `\n`, shows what it stands for: a line break. A number or text where no type is expected, such as `Console.print(1)`, shows nothing.

A file that cannot be read has no names until it can; its reading error is shown.

## Inlay hints

A value written bare, `0` or `["Ada", "Bo"]`, takes its type from where it is.
Inlay hints show what the text leaves out, without changing it:

| Where                                     | Hint                                      |
| ----------------------------------------- | ----------------------------------------- |
| A value given to a call, `echo(x)`, `Console.print(names)`, `main(["build"])`, `price.withTip(50)` | The parameter's name before it: `value: names`, `tip: 50` |
| A number or text in a list, `["Ada", "Bo"]` | Its type after it: `"Ada": Name`        |
| A number or text that `return` gives, `return 0` | Its type after it: `0: ExitCode`  |
| A number or text after `returns` in a test, `Users.count() returns 1` | Its type after it: `1: Count` |

A value written as exactly the parameter's name, `echo(request)` for the parameter
`request`, takes no hint: it would repeat it. Elsewhere a number or text has its type
written next to it already, `let a: Meters = 3`, or a part's name, `(x = 0)`, and takes
none. A file that cannot be read has no hints.

Each check the [verifier](./verification) proves is marked too. Its tooltip gives the
range that proved it:

| Where                                     | Hint                                      |
| ----------------------------------------- | ----------------------------------------- |
| After a return guarantee, `ensures result >= 0` | `✓ proved`; tooltip: the result's range |
| At the end of a line whose call meets its requirement, `removeOne(5)` | `✓ x > 0`; tooltip: the argument's range |
| At the end of a line whose call meets a requirement between parameters, `withdraw(5, 3)` | `✓ amount <= balance`; tooltip: it holds for every value the arguments can take, or the caller requires it too |
| At the end of a guarantee written as an expression, `ensures result == minute / 15 * 15` | `✓ proved`; tooltip: the verifier ran the function on every input its requirements accept |

A check that fails has an error instead, and a file that does not type-check has no
marks. "Proved" is the verifier's: Lean proves that a check it accepts holds.

## Errors

A saved `.bm` file's [name](./files) is checked as well (N1), and its error is
shown at the start of the file, where it covers nothing. Unlike `buttermilk check`,
which stops at that error, the server also shows the text's own errors: a file
being written is worth checking before it is renamed. A document not yet saved
has no name to check.

A document's [imports](./imports) are loaded as `buttermilk check` loads them: each
from the document's folder, `std.` ones from the standard library. An imported file
open in the editor is read as it stands there, saved or not, so a change to it shows
at once in every open file that imports it. A document not yet saved has no folder,
so only its `std.` imports can be found.

A call that cannot be shown to meet its function's [requirement](./verification)
(K4) also points at the clause it broke: `removeOne`'s `requires x > 0`, as related
information on the error. Zed marks the clause itself; VS Code shows related
information only in the error's hover, so its extension also marks the clause
with a note that links back to the call. The verifier gives the clause; a clause in an imported
file is not pointed at, since that file is not the document.

## Verifier facts

`buttermilk/facts`, a request of the server's own, answers what the verifier knows at
a position. It gives the ranges known before the first step after the position's
line, in the same function or test, or before its `return` when no step is left;
and each check on that line with its outcome. A file that does not type-check, or a
position outside a function or test, has none. VS Code shows the answer in a panel
([plugins](./plugins)).

## In Lean

`Buttermilk/Names.lean` lists every name in a file with the declaration it refers
to, by the rules above, and `Buttermilk/Hints.lean` its inlay hints; `ButtermilkLsp/` answers the editor from that list,
`check` and `format`. The list is tested, not proved, against the checker.

## Deferred

- Completion, and the names a position may take.
- Names in other files: a program is one file so far.
