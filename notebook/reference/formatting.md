# Formatting

**Status:** Decided

Every Buttermilk file has one canonical layout. The formatter is part of the
compiler, `buttermilk fmt`, and has no options: a file is either in this layout
or the formatter puts it there.

## Layout

```bm
type Meters: int
op Meters: +

type Point: (x: Meters, y: Meters)
type Shape: circle(radius: Meters) | square(side: Meters)

let origin: Point = (x = 0, y = 0)
let s: Shape = circle(radius = 5)
```

| Rule | Layout                                                 |
| ---- | ------------------------------------------------------ |
| F1   | One space after `type`                                 |
| F2   | No space before `:`, and one space after it            |
| F3   | One declaration per line                               |
| F4   | The file ends with a single newline; a file with no declarations is empty |
| F5   | Inside a declaration: no space before `:` or `,` and one after; one space on each side of `\|`, `=`, `+` and `-`; no space just inside parentheses, none between a tag and its `(`, and none around `.` |
| F6   | Keep each declaration header on one line. Each [function clause](./verification) begins a new line indented two spaces, followed by the opening brace on its own line |
| F7   | One blank line wherever the kind of declaration changes (`type`, `op`, `let`, `fn`), and none between declarations of the same kind, except functions: each function has a blank line before it, since a function spans lines. An `op` on the type declared just above it follows it with no blank line. Tests, like functions, each have a blank line before them. Inside a `platform`, its members are written in groups, in this order: `in` types, `out` types, `in out` types, functions with no clause, functions that only assume, functions that only promise, and functions that do both. Each group keeps the order its members were written in. One blank line comes between groups, and before each function with a clause, since it spans lines. No other blank lines |
| F8   | In a function's or test's body, each step on its own line, indented two spaces, and `}` on its own line |
| F8   | Indent each block by two more spaces. Write `==` and `!=` together with a space on each side in a predicate. Keep `else` and `else if` on the line with the preceding closing brace |
| F9   | A `match` is a value: it stays on the line of what it follows, such as `return`, `=` or `(`, and starts a line only as a block's last value. Write each arm's `=>` together with a space on each side, and start each arm on its own line. A block's last value starts its own line after the step before it, a value written with parts, `(n = n)`, included. A `list<…>` keeps `<` and `>` against its item, in a platform as at the top level |

## The command

`buttermilk fmt <file>` rewrites the file in the layout, as `go fmt` and `zig fmt`
do, and prints nothing. A file already in the layout is not written. A file that
cannot be read is left as it is, and its reading error is printed. It exits with 0
on success and 1 on any failure.

Every example in the repository is in the layout: each `.bm` file and each `bm`
block in the notebook. `make format`, part of `make check`, fails on one that is
not and names it.

## How the formatter works

Text is read into a concrete syntax tree (CST), which keeps every character of
the text, spaces and line breaks included. The tree is nested as the text is, as
tree-sitter's is: a node for each declaration, and inside it a node for a type's
parts and each part, its choices and each choice, and a value's tag, its parts and
each part. Whitespace before a node belongs to the node around it. The AST is derived from the CST. The
formatter works on the CST and writes it back as text in the layout above.

| Promise              | Means                                                        |
| -------------------- | ------------------------------------------------------------ |
| Lossless             | A CST written back as text, unformatted, is the original text |
| Same AST             | The AST derived from the CST is the one the parser gives     |
| Meaning kept         | A formatted file has the same AST, apart from positions and the order of a platform's members |
| Idempotent           | Formatting a formatted file changes nothing                  |

Each promise is a theorem, stated in Lean before the code it is about.

## In Lean

The promises are stated in
[`lean/ButtermilkText/FormatSpec.lean`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/ButtermilkText/FormatSpec.lean),
before the code they are about, over any CST and functions:

<<< lean:lean/ButtermilkText/FormatSpec.lean#promises

Lean proves all four of the real reader, AST and formatter, for every text, in
[`lean/ButtermilkText/FormatProofs.lean`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/ButtermilkText/FormatProofs.lean):
`lossless`, `sameAst`, `meaningKept` and `idempotent`.

None of these proofs reads the grammar. The grammar reads a file's significant
tokens, words and punctuation, by their kind and text only, and positions are
attached afterwards. The formatter writes those same tokens with the layout's
whitespace between them. So meaning kept and idempotent rest on one fact about the
lexer: the formatted text lexes back into exactly the tokens it was written from.
Grouping a platform's members moves tokens, so the formatter checks each grouping
as it formats: it keeps one only when the grammar reads the grouped tokens, the two
ASTs are the same once each has its platforms' members in groups, and grouping
again changes nothing. Otherwise it writes the tokens in the order they came.
A new construct in the grammar leaves these proofs as they are.

What is proved is the text the formatter gives. Rewriting the file, in
`buttermilk fmt`, is tested.

## Why it is built in

The formatter uses the compiler's own parser, so the two cannot disagree about
the syntax, and an agent needs one tool, with one style and nothing to
configure. Go, Zig and Gleam build their formatters in the same way.

## Deferred

- Comments, and where they go.
- Breaking a long declaration across lines; Go's formatter never does.
