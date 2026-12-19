# Lists

**Status:** Decided

## The problem

A program launched from a console receives its arguments, any number of texts.
Buttermilk has no type for "any number of values", so `main` cannot take them.

## How proof languages model lists

| Language | List | One or more |
| --- | --- | --- |
| Lean | `List α`, inductive: `nil` or `cons head tail` | A subtype, `{ xs : List α // xs ≠ [] }` |
| Dafny | `seq<T>`, a built-in immutable sequence with a length | A subset type, `s: seq<T> \| \|s\| > 0` |
| Coq | `list A`, inductive | `{ l : list A \| l <> nil }` |
| F\*, Liquid Haskell | An inductive list | A refinement, `{v:[a] \| len v > 0}` |
| Agda, Haskell | `List`, `[a]` | A separate type: a head and a tail list |

One base list type, and "one or more" a restriction on it, not a second kind of
list. Buttermilk follows Dafny: a sequence, which every target has as an array.

## Decided

- **A list holds zero or more values of one type, in order, and never changes.**
- **Through a declared type only**, as every primitive is: a list of names means
  something in the domain, so it has a name.

  ```bm
  type Names: list<Name>
  type Arguments: list<Text>+
  ```

  `list` is lowercase, as `int` and `string` are. `+` after the type means one or
  more, as in a regular expression; without it, the list may be empty. Only the
  built-in `list` takes a type; programs do not declare generic types.
- **A list is written in brackets**, each item fitting the item type; `[]` is the
  empty list, an error for a one-or-more list:

  ```bm
  let names: Names = ["Ada", "Bo"]
  let none: Names = []
  let args: Arguments = ["build"]
  ```

- **Operations are granted, one at a time**, as `+` is to a number type: the
  language knows `count` and `first`, and a list type has only those its `op` line
  grants. Using one not granted is an error, as O4; granting one nothing uses is
  unused, as U5. `first` is granted only to a one-or-more list, where it cannot
  fail.

  ```bm
  op Arguments: first, count
  ```

- **`count` gives a `Count`**, a type stored as an `int`: the standard library's,
  `import std.lists { Count }` (L5).
  It has no operations of its own: `op Count: +` grants one.

## The standard library

`Count` is in the standard library, `std/lists.bm`, an ordinary declaration a
program imports. The list operations stay built in until Buttermilk can define a
list itself.

- **Shown as written**, by the reference and by each target's own `show`, never a
  language's printing: `Console.print(["Ada", "Bo"])`, `Console.print([])`.
- **In the targets**, a list type is its language's list, unchangeable where it can
  be; `+` is Buttermilk's to check, not the targets':

  | | `type Names: list<Name>` | `["Ada", "Bo"]` |
  | --- | --- | --- |
  | TypeScript | `readonly Name[]`, branded | `["Ada" as Name, "Bo" as Name] as Names` |
  | Go | `type Names []Name` | `Names{"Ada", "Bo"}` |
  | Java | `record Names(java.util.List<Name> value)` | `new Names(java.util.List.of(…))` |

## `main`'s arguments

`main` declares only what it uses ([`main`](./effects#main)): a program that wants
its arguments models them as its own type, usually a list, and takes it.

## Rules

| ID | Rule |
| -- | ---- |
| L1 | A list's items are of a declared type: `list<Name>`, not `list<string>` |
| L2 | A one-or-more list, `list<Name>+`, is never empty |
| L3 | Only a list is written in brackets |
| L4 | `first` is granted only to a one-or-more list |
| L5 | `count` gives a `Count`, a type stored as `int`: `import std.lists { Count }` |
| P29 | `,` or `]` after a list's item |
| P30 | A list type is written `list<Name>`, or `list<Name>+` |

## Moving to the standard library

Lists are built in until Buttermilk can define them; then `List` moves to the
standard library, beside `Count`, and the transpilers map them to each target's own list
([Imports and the standard library](./imports)).

## Not decided yet

- Going over every item, which needs functions as values or a loop.

## Reporter commit deduplication

`targets/conformance/examples/deduplicate_commits.bm` ports the deduplication
step in Reporter's `finishImport`. The example takes the commits to merge.
It keeps one copy of each SHA and rejects a SHA with inconsistent timestamps.
On success it returns commits in first-appearance order. Reporter applies its
date filter and SHA sort after deduplication.

A pure fold can look up a commit in the list already accepted. Text equality
compares the SHAs. Two ordered comparisons distinguish equal timestamps from
a conflict. A lookup scans the accepted list, so this version can do quadratic
work. A map would support direct lookup for larger histories.

The new commit must be appended to the accepted list. In this example,
`CommitLists.append` supplies that operation through a platform contract. Its
test implementation returns a new list with the commit at the end. A native
append is the collection operation needed to make this slice pure. The example
does not require a native lookup operation.

The optional comparison uses the generated TypeScript and Reporter's actual
`finishImport`. It covers every list of up to four commits drawn from three
SHAs and two timestamps. It compares the deduplicated rows before date
filtering and checks that Reporter keeps the previous history on conflict.

```sh
lean/.lake/build/bin/buttermilk ir targets/conformance/examples/deduplicate_commits.bm > /tmp/deduplicate_commits.json
node targets/typescript/buttermilk-ts.ts /tmp/deduplicate_commits.json /tmp/deduplicate_commits
node targets/conformance/compare-reporter-deduplication.mjs \\
  ../legacy-code/apps/reporter /tmp/deduplicate_commits/generated/deduplicate_commits.ts
```
