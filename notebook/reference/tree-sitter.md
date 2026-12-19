# Tree-sitter grammar

**Status:** Decided

Buttermilk files end in `.bm`. Editors read them with a tree-sitter grammar, in
[`tree-sitter-buttermilk/`](https://github.com/LegacyCodeHQ/buttermilk-lang/tree/main/tree-sitter-buttermilk),
for highlighting and structure. The grammar decides nothing about the language:
the Lean reader is the language, and the grammar follows it.

## The promise

| Promise     | Means                                                                   |
| ----------- | ----------------------------------------------------------------------- |
| Same files  | The grammar reads without error exactly the files that `buttermilk ast` reads |
| Same shape  | A file the grammar reads has the nodes the [CST](./formatting#how-the-formatter-works) has: a declaration, a type's parts and each part, its choices and each choice, and a value's tag, its parts and each part |

Same files is tested, not proved. The check runs every example in the grammar's
corpus, every `.bm` file in the repository, every `bm` example in this notebook,
and many more texts written from the grammar's tokens, through both
`buttermilk ast` and `tree-sitter parse`. A text is read when `buttermilk ast`
exits with 0, and when `tree-sitter parse` finds no `ERROR` or `MISSING` node in
it.

Same shape is tested on the corpus: each example in it states the tree the
grammar must give, and the check compares that tree's nodes with the CST's for the
same text, from `buttermilk-shape`, a command for tests only. Tokens such as names
and numbers are left out, since the CST does not make them nodes.

## Drift

The language changes first, in Lean, and the grammar follows; while it has not,
the two have drifted. Drift does not stop `make check`, so a change to the
language is never held back by tooling that has not caught up. `make check`
reports it instead, in three parts:

| Part      | Says                                                                  |
| --------- | --------------------------------------------------------------------- |
| Inventory | The keywords, punctuation and CST node kinds that Lean has and the grammar does not, or the other way round |
| Texts     | The texts one reads and the other does not, the shortest first, and each `.bm` file or `bm` example among them by name |
| Shapes    | Each corpus example whose tree has other nodes than the CST of its text |

`make tree-sitter-strict` fails on any drift, to show that a gap is closed.

What is wrong on its own still stops `make check`, whatever the other reader
does: a corpus example whose tree is not the one it states, and a `.bm` file or
`bm` example that `buttermilk ast` does not read, since an example must be
Buttermilk.

## Reading the same text

The grammar reads text as [the Lean lexer](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/ButtermilkText/Lex.lean)
does, so these follow it exactly:

- Whitespace is a space, a tab, a carriage return or a line feed, and nothing
  else. Any other character, a non-breaking space included, belongs to a word.
- A word is a run of characters that are not whitespace or one of `: , ( ) | =`.
- `type` and `let` are keywords, and no name may be one. A longer word that
  starts with one, such as `typed`, is a name.
- A number is a word of ASCII digits and nothing else. `12a` is a name.

## How it grows

The grammar is written one construct at a time, in the order the reader gained
them, and each construct's texts join the check as it is added. `make check`
tests only the constructs the grammar has so far.

## Highlighting

`queries/highlights.scm` says what each piece of a file is, in tree-sitter's
common names, so editors color it without setup: `type`, `let`, `op`, `fn`,
 `needs`, `return`, `entry`, `platform`, `in`, `out`, `test`, `returns`, `import`,
`requires`, `ensures`, `match`, `if` and `else` are keywords. The path of an import, such as
`std.lists`, is a module. A type’s name, what it is stored
as, a part's type, the type an operation is on, what a function returns, a
platform's name, a platform type's name, the platforms a function needs and the platform before an operation's call are types; a function's name,
where declared and where called, and the entry point a test calls, is a function; a type's function, where called on a value (`price.doubled()`), is a method; a receiver, `(money: Money)`, is a parameter; and a platform's operation, where declared and where called, is a
method; a choice, the tag that picks it and a match arm's tag are constructors; a part's name is a
property; a value's name is a variable; an operation's parameters and a platform
operation's parameters are parameters; `list` in `list<Name>` and its item are types, as `int` is; `first` and `count` on an `op` line are methods; `+` and `-`, a clause's `>` and `=`, a match arm's `=>`, and `==` and `!=` in a condition or on an `op` line, are operators; a `requires` clause's subject is a parameter and an `ensures` clause's `result` a keyword; a number is a number; text is a string, and an escape in it (`\n`) is an escape. A
name alone in a value, such as `on`, may be a tag or a value, and the grammar
cannot tell which, so it is left uncolored. `make check` runs the queries on a sample,
so a node they name that the grammar no longer has fails it.

`Upper.word(` at the start of a `let` step's value, of a test's line, or of a line in
a [match](./match) arm's or an `if` branch's block, is a platform's operation, as Lean reads it; anywhere
else it is a type's function called on a value. The grammar tells a capitalized word
from a name only there.

`queries/outline.scm` gives an editor's outline: each declaration, listed by its
name with the keyword before it (`type Point`, `entry fn main`, `test hello`), and inside a type
its parts and choices, inside a platform its types and operations. `make check` runs it on
the sample too.

`queries/brackets.scm` pairs `(` `)`, `{` `}` and `[` `]`, so Zed highlights the bracket
that matches the one at the cursor. `make check` runs it on the sample, and the Zed
extension keeps a copy of it, as of the other two.

## In editors

Editors that read tree-sitter, such as Zed, Neovim and Helix, use the grammar
and its queries as they are. They build it from its generated parser, `src/`,
which is committed; `make check` fails if it is not what `grammar.js` generates.
The Zed extension in
[`editors/zed/`](https://github.com/LegacyCodeHQ/buttermilk-lang/tree/main/editors/zed)
pins the grammar at a commit, and `make check` reports when the grammar has
changed since. Cursor and VS Code color with TextMate grammars,
not tree-sitter, so the extension in
[`editors/vscode/`](https://github.com/LegacyCodeHQ/buttermilk-lang/tree/main/editors/vscode)
runs the same grammar and queries, built to WebAssembly, and gives the editor
what each piece is as semantic tokens, in place of a second grammar. Its errors
and formatting come from `buttermilk check` and `buttermilk fmt`, not from the
grammar, so they are the language's own. `make check` tests the tokens it gives,
and its errors and formatting against the real command.

## In this notebook

The notebook colors its `bm` examples with the same grammar and queries, built to
WebAssembly, in place of a second grammar for the page renderer. An example the
grammar does not read yet is drift: the build warns, and colors it only as far as
the grammar reads it. An example of syntax decided here that the Lean reader does
not read yet is marked `bm unread`, and is neither checked nor warned about.

## Deferred

- What the grammar does with text it cannot read. Tree-sitter recovers from
  errors in its own way, so only whether a text is read is compared, never the
  error.

