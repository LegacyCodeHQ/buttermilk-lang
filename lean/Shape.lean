import ButtermilkText

/-!
# The shape of a CST, for tests only

`buttermilk-shape <file>` prints the nodes of the file's CST, nested as they are,
with each node kind named as the tree-sitter grammar names it (`typeDecl` is
`type_decl`) and no tokens: `(file (type_decl (parts (part) (part))))`. The
grammar's corpus is compared against it (`make tree-sitter`). It is not one of
`buttermilk`'s commands.

`buttermilk-shape --reads <list>` takes a file of paths, one a line, and prints for
each, in order, `1` if `buttermilk ast` reads it and `0` if not: one process for many
files, where `buttermilk ast` would take one each.
-/

open ButtermilkText

/-- A node kind as the grammar names it: `typeDecl` is `type_decl`. -/
def kindName (kind : NodeKind) : String :=
  let name := ((toString (repr kind)).splitOn ".").getLast!
  String.join (name.toList.map fun c =>
    if c.isUpper then "_" ++ c.toLower.toString else c.toString)

/-- The nodes of a CST, without its tokens. -/
partial def shape : Cst → Option String
  | .token .. => none
  | .node kind children =>
    some ("(" ++ " ".intercalate (kindName kind :: children.filterMap shape) ++ ")")

def main (args : List String) : IO UInt32 := do
  match args with
  | ["--reads", list] =>
    let paths := (← IO.FS.readFile list).splitOn "\n" |>.filter (· ≠ "")
    let out ← IO.getStdout
    for path in paths do
      let reads := (parse (← IO.FS.readFile path)).isOk
      out.putStrLn (if reads then "1" else "0")
    pure 0
  | [path] =>
    match readCst (← IO.FS.readFile path) with
    | .ok cst => IO.println ((shape cst).getD ""); pure 0
    | .error e => IO.eprintln e.render; pure 1
  | _ => IO.eprintln "usage: buttermilk-shape <file>"; pure 2
