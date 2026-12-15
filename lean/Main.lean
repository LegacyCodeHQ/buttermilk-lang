import ButtermilkText

/-!
# The `buttermilk` command

`buttermilk ast <file>` reads a file and prints its AST, or the error that stops it
being read.
-/

open Buttermilk ButtermilkText

def usage : String :=
  "usage: buttermilk ast <file>"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["ast", path] =>
    let text ← IO.FS.readFile path
    match parse text with
    | .ok file =>
      IO.println (repr file)
      pure 0
    | .error e =>
      IO.eprintln e.render
      pure 1
  | _ =>
    IO.eprintln usage
    pure 2
