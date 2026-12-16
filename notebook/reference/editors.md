# Editors

**Status:** Decided

`buttermilk lsp` is a language server: editors such as Zed and VS Code start it and
ask it about a file as it is being written. It is part of the `buttermilk` command,
so everything it says comes from the language as Lean specifies it, not from the
editor.

| Feature          | Gives                                                          |
| ---------------- | -------------------------------------------------------------- |
| Errors           | Every error `buttermilk check` finds, where it is, with its fix |
| Formatting       | The text in the [layout](./formatting), as `buttermilk fmt` writes it |
| Highlight        | Every use of the name under the cursor, and its declaration    |
| Go to definition | The declaration of the name under the cursor                   |
| References       | Every use of the name under the cursor, and its declaration    |
| Rename           | The name under the cursor changed at its declaration and every use |
| Hover            | The line that declares the name under the cursor               |

## Names and what they refer to

A use refers to a declaration by the rules the checker applies, so the server
never finds a declaration the checker would not:

| A name written as        | Refers to                                                 |
| ------------------------ | --------------------------------------------------------- |
| A type, anywhere         | The first `type` declared with that name                  |
| A value's head, `total` or `p` in `p.x` | A parameter of the `op` it is in, or a value `main` declared before it, or else a value declared with `let` |
| A name alone where a value of a type with choices is expected | That type's choice with that tag, when no value has the name |
| A tag with parts, `circle(radius = 5)` | The choice of the expected type with that tag    |
| A part in a value, `x` in `(x = 0)` or `p.x` | The part of that name declared in the type the value has |

A declaration refers to itself. A primitive (`int`) and a built-in type
(`ExitCode`) are declared by no line in the file, and a service (`Console`) and its
operations by none at all, so they have no declaration to go to and are not
renamed. A name the checker does not resolve, such as a misspelled one, refers to
nothing.

A file that cannot be read has no names until it can; its reading error is shown.

## Errors

A saved `.bm` file's [name](./files) is checked as well (N1), and its error is
shown at the start of the file, where it covers nothing. Unlike `buttermilk check`,
which stops at that error, the server also shows the text's own errors: a file
being written is worth checking before it is renamed. A document not yet saved
has no name to check.

## In Lean

`Buttermilk/Names.lean` lists every name in a file with the declaration it refers
to, by the rules above; `ButtermilkLsp/` answers the editor from that list,
`check` and `format`. The list is tested, not proved, against the checker.

## Deferred

- Completion, and the names a position may take.
- Names in other files: a program is one file so far.
