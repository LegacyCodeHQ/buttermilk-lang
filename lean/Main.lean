import ButtermilkText

/-!
# The `buttermilk` command

- `buttermilk ast <file>` prints the file's AST, or the reading error that stops it.
- `buttermilk check <file>` prints nothing when the file is valid; otherwise the
  reading error that stops it, or every rule error.

Each exits with 0 on success and with 1 on any failure: an error in the file, a
file that cannot be opened, or wrong arguments. The message on stderr says which,
as rustc, clang, gcc and tsc do. What each prints is `ButtermilkText/Command.lean`.
-/

open Buttermilk ButtermilkText

/-- Why a file could not be opened, in a few words. -/
def cannotRead : IO.Error → String
  | .noFileOrDirectory .. => "no such file"
  | .permissionDenied .. => "permission denied"
  | .inappropriateType .. => "not a file"
  | e => toString e

def usage : String :=
  "usage: buttermilk ast <file>\n       buttermilk check <file>"

/-- Read the file, run the command on its text, and print what it says. -/
def run (command : String → Outcome) (path : String) : IO UInt32 := do
  match ← (IO.FS.readFile path).toBaseIO with
  | .error e =>
    IO.eprintln s!"error: cannot read `{path}`: {cannotRead e}"
    pure 1
  | .ok text =>
    let outcome := command text
    unless outcome.stdout.isEmpty do IO.println outcome.stdout
    unless outcome.stderr.isEmpty do IO.eprintln outcome.stderr
    pure outcome.exit

def main (args : List String) : IO UInt32 := do
  match args with
  | ["ast", path] => run astCommand path
  | ["check", path] => run checkCommand path
  | _ =>
    IO.eprintln usage
    pure 1
