# Imports and the standard library

**Status:** Decided, not built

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

## Unused, across files

- **The unused rules hold for the program:** the file checked and every file it
  imports. A declaration in an imported file is used when anything in the program
  uses it, and what a library declares but the program does not use is not
  reported: a library serves many programs.
- **An imported name nothing uses is an error,** a new U rule: remove it from the
  import.

## The standard library

The standard library is Buttermilk files, read as any other: what it declares can
be opened and read.

- **`Count` moves there**, `type Count: int`, in `std/lists.bm`. A file that grants
  a list `count` imports it.
- **`List` is defined in Buttermilk,** once the language can write it:

  ```bm unread
  type List<T>: empty | item(first: T, rest: List<T>)
  ```

  It needs two features Buttermilk does not have: type parameters, `<T>`, and
  recursion, for `count` to walk a list to its end. Recursive choices it already
  has: `type Path: step(rest: Path) | end`.
- **The definition is what a list means,** checked in Lean. **The transpilers map
  the library's `List`** to each target's own list, as they do today: an array in
  TypeScript, a slice in Go, a `java.util.List` in Java. The generator writes that
  mapping, so `generated/` still imports nothing; a runtime package per target can
  come later, if the native parts grow beyond lists. The conformance tests check
  that the native list behaves as the definition says.
- **Then today's built-in lists go away:** `list<Name>`, `count` and `first` become
  the library's. Until then they stay built in, and `list`, `count` and `first`
  stay unreserved, as `+` is: the reader knows them by where they are.

## In order

1. Imports.
2. Type parameters.
3. Recursion, with a way to prove a recursive function ends.
4. `List` and `Count` move to the standard library.

## Not decided yet

- How a type parameter is written and checked.
- How a recursive function is proved to end.
- Renaming on import.
