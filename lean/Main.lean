import ButtermilkText

/-!
# The `buttermilk` command

`buttermilk ast <file>` reads a file and prints its AST, or the error that stops it
being read.

It exits with 0 when the file is read and its AST printed, and with 1 on any
failure: a reading error, a file that cannot be opened, or wrong arguments. The
message on stderr says which, as rustc, clang, gcc and tsc do.
-/

open Buttermilk ButtermilkText

/-- Why a file could not be opened, in a few words. -/
def cannotRead : IO.Error → String
  | .noFileOrDirectory .. => "no such file"
  | .permissionDenied .. => "permission denied"
  | .inappropriateType .. => "not a file"
  | e => toString e

def usage : String :=
  "usage: buttermilk ast <file>"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["ast", path] =>
    let text ← match ← (IO.FS.readFile path).toBaseIO with
      | .ok text => pure text
      | .error e =>
        IO.eprintln s!"error: cannot read `{path}`: {cannotRead e}"
        return 1
    match parse text with
    | .ok file =>
      IO.println (repr file)
      pure 0
    | .error e =>
      IO.eprintln e.render
      pure 1
  | _ =>
    IO.eprintln usage
    pure 1
