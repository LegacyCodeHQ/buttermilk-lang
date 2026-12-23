# Files

**Status:** Decided

A Buttermilk file's name is snake_case: `points.bm`, `my_points.bm`.

## The rule

The stem, the name without `.bm`, starts with a lowercase ASCII letter, then has
only lowercase ASCII letters, digits and `_`.

| Name             | Is                                   |
| ---------------- | ------------------------------------ |
| `points.bm`      | Valid                                |
| `my_points.bm`   | Valid                                |
| `points2.bm`     | Valid                                |
| `my-points.bm`   | N1: write `my_points.bm`             |
| `myPoints.bm`    | N1: write `my_points.bm`             |
| `2d.bm`          | N1: starts with a digit              |

## Why

Every target uses the file's name, such as Go's package name, so it has to be a
name every target can use as it is. Naming conventions differ:

| Language            | Files are named |
| ------------------- | --------------- |
| Rust, Python, Go    | snake_case, `my_points.rs`; Rust warns on anything else |
| Java, Kotlin        | PascalCase, after the class the file holds |
| TypeScript          | No rule; kebab-case and camelCase are both common |

snake_case is the overlap: Rust, Python and Go use it as it is. A target whose
language names files another way renames them, as it renames anything else that
clashes ([The IR](../targets/ir), decision 5).

## Rules

| ID | Rule | Why | Write instead |
| -- | ---- | --- | ------------- |
| N1 | A file name is snake_case: it starts with a–z, then has only a–z, 0–9 and `_` | Every target can use it as a name, as it is | `my_points.bm`, not `my-points.bm` or `myPoints.bm` |

`buttermilk check`, `ir`, `test` and `fmt` check the name first, and a name that breaks N1
stops them before the file is read:

```
error[N1]: file name `my-points.bm` is not snake_case
  at 1:1
  found: `my-points.bm`
  write: rename it to `my_points.bm`
```

The error suggests the name in snake_case: uppercase letters are lowered, with
`_` before each one that is not first, and `-` and spaces become `_`. When that is
still not valid, as for a name starting with a digit, it states the rule instead.

## In Lean

The rule and its checker are in
[`lean/Buttermilk/FileName.lean`](https://github.com/LegacyCodeHQ/buttermilk-lang/blob/main/lean/Buttermilk/FileName.lean):

<<< lean:lean/Buttermilk/FileName.lean#valid-file-name

The checker reports no N1 exactly when the name follows the rule:

<<< lean:lean/Buttermilk/FileName.lean#file-name-proof

## Not decided yet

- A file whose name does not end in `.bm`.
- Where the error's position points, since a file name has no line or column.
- More than one file, and how one file uses another.

## Lookup cost

Decided. Resolving many positions in one parse can use one array of
significant tokens. A position beyond its end still resolves to the end of
the source. Compiled name lookups may stop at the first matching declaration
without building the full list of types or functions. This includes types
inside platforms, in source order, even before duplicate names are diagnosed.
Check equivalence to the list definitions in Lean. These changes leave the
set of inputs examined by the verifier unchanged.
