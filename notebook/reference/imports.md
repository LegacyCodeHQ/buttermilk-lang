# Imports and the standard library

**Status:** Decided and built

## The problem

A program is one file, and a file uses only what it declares. What the language
provides beyond that, `Count`, lists and their operations, is built in: nothing in
a program says where it comes from. A standard library written as Buttermilk
files, imported as any other file is, makes it explicit: nothing is hidden.

## Imports

```bm unread
import shapes { Circle, area }
import std.lists { Count }
```

- **A file is named by its name, without `.bm`:** `import shapes` is `shapes.bm`
  next to the importing file. File names are already `snake_case` words (N1).
  `std.` names the standard library: `std.lists` is `lists.bm` in its folder, not
  in the program's.
- **An import lists every name it takes.** Nothing comes in unnamed: each name a
  file uses is declared in it, or listed in one of its imports.
- **What can be imported:** types, values, functions and platforms, by name. A
  type brings its operations, parts and choices with it: importing `Meters` brings
  its `+`. Entry points and tests are never imported: only the platform calls an
  entry point, and a test belongs to its own file.
- **A name clash is an error:** two imports bringing `Circle`, or an import
  bringing a name the file declares. Renaming on import, `Circle as Round`, can be
  added later without breaking anything.
- **Imports form no cycle.** A file never imports, directly or not, a file that
  imports it, so each file is checked after the files it imports, as in Go and
  OCaml. It follows O8: nothing depends on itself.

## Rules

| ID | Rule |
| -- | ---- |
| I1 | An import names a file that exists: `shapes` is `shapes.bm` next to the file, `std.lists` the standard library's `lists.bm` |
| I2 | An import takes names the file declares and gives: a type, a value, a function that is no entry point and belongs to no type, or a platform |
| I3 | A name is declared once in a program, and taken once in a file |
| I4 | A file uses only what it declares or imports; a type brings its parts, choices, operations and functions, a platform its types and operations |
| I5 | Every imported file is valid and its contracts verify, apart from what nothing uses |
| I6 | Imports form no cycle |
| U14 | A file uses every name it imports |
| P32 | Imports come before every declaration |
| P33 | An import names a file, then the names it takes in braces |

Until there are namespaces, a program's files are combined into one, which the
checker checks as it checks any file: what another file declares comes first,
without its tests, and its errors are that file's, reported at the import that
brings it (I5). `check_eq_nil_iff` holds for the combined file, and the import
rules around it are stated in Lean, `ValidImports` in `ButtermilkText/Program.lean`,
with `importErrors_eq_nil_iff`, the proof that the checker finds no error in a
file's imports exactly when they are valid:

<<< lean:lean/ButtermilkText/Program.lean#valid-imports

The reference runs a program's own tests on the combined file. The IR says which
file each declaration is in, and lists the files, each with its imports, so each
target writes a file of its own for each `.bm` file.

## Checking a program with imports

Check each dependency's language rules and verify its contracts before
accepting the program. Report a dependency's error as I5 at the import that
brings it into the program. Run only the checked file's tests.

Ignore unused declarations and imports in a dependency before deciding whether checking
can proceed to verification. For example, a library may offer an arithmetic
operation that one application never uses. If the application claims a function
increases its input but the function returns the input unchanged, checking
still reports the failed guarantee. The same failed guarantee in a library is
an import error, even when its application does not rely on the guarantee.

## Unused, across files

- **The unused rules hold for the program:** the file checked and every file it
  imports. A declaration in an imported file is used when anything in the program
  uses it, and what a library declares but the program does not use is not
  reported: a library serves many programs.
- **An imported name nothing uses is an error,** a new U rule: remove it from the
  import.

## Building it

- **One generated file per `.bm` file**, so generated code traces back to where it
  came from: TypeScript `generated/shapes.ts`, importing `./lists.ts`; Go
  `generated/shapes.go`, all one package; Java a class per file, `Shapes`, for its
  values and functions, types having files of their own already.
- **One IR for the whole program,** a list of its files, each with its
  declarations and what it imports: a program is checked as a whole, and the proofs
  are about programs. The target writes one file per entry.
- **`std` ships with `buttermilk`,** in a `std/` folder installed beside it, so the
  language and its library always match, and a project needs no setup. Its files
  are plain `.bm`, to be read.
- **Checking a file runs its own tests only.** An imported file's tests run when it
  is checked itself: they check that file, and need not run again in every program
  that imports it.
- **A library is tested through entry points, as a stopgap.** A test calls only an
  entry point, and a library has none of its own, so it declares entry points that
  call its functions, for its tests to call. Each also gets a placeholder in a
  target's `agent/`, clutter that does no harm. Once Buttermilk has a verifier,
  proving what a function does, they go: existing means fill the gap until then,
  rather than a new one built for it.

## The standard library

The standard library is Buttermilk files, read as any other: what it declares can
be opened and read.

- **`Count` is there**, `type Count: int`, in `std/lists.bm`. A file that grants
  a list `count` imports it, `import std.lists { Count }`, or declares a `Count`
  stored as `int` of its own (L5). `std/lists.bm`
  has an entry point only for its test, the stopgap above. `make check` checks
  every file in `std/`.
- **`appendItem` is an explicit import.** The compiler supplies it from `std.lists`.
  Its signature depends on the concrete list passed as its first argument. Importing
  only the primitive brings no source declarations from `std.lists`.
- **Lists stay built in.** `list<Name>`, `count` and `first` are the language's,
  and the transpilers map a list to each target's own: an array in TypeScript, a
  slice in Go, a `java.util.List` in Java. `list`, `count` and `first` stay
  unreserved, as `+` is: the reader knows them by where they are.

## Dropped: `List` in Buttermilk

The plan was to write `List` itself in the standard library:

```bm unread
type List<T>: empty | item(first: T, rest: List<T>)
```

That needed two features Buttermilk does not have: type parameters, `<T>`, and
recursion, for `count` to walk a list to its end. A
[`for` expression](./for) now walks any list or range and always ends, and no
port has needed a list Buttermilk defines itself, so neither feature is planned.
A port that needs one brings it back.

## Not decided yet

- Renaming on import.
