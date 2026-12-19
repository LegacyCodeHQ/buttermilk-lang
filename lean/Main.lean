import ButtermilkText
import ButtermilkLsp.Server

/-!
# The `buttermilk` command

- `buttermilk ast <file>` prints the file's AST, or the reading error that stops it.
- `buttermilk check <file>` prints nothing when the file is valid; otherwise the
  reading error that stops it, or every rule error.
- `buttermilk ir <file>` prints the file's IR as JSON, when it is valid: what each
  target reads.
- `buttermilk test <file>` runs the file's tests and compares each test's recording
  with the one kept in its snapshot file, `snapshots/<name>/<test>.snapshot` next to
  it; it prints nothing when they match, and each difference when they do not.
  `buttermilk test --update <file>` writes the snapshot files from the recordings,
  printing the tests whose recordings changed (notebook: reference/tests#snapshots).
- `buttermilk review <file>` prints each assumption of a platform's operation, which
  nothing can check, with where it is declared: what a reviewer verifies by hand.
- `buttermilk lsp` is a language server for editors, on standard input and output
  (notebook: reference/editors).
- `buttermilk fmt <file>` rewrites the file in the canonical layout, printing
  nothing; a file that cannot be read is left as it is, and its error printed.

`check`, `ir`, `test`, `review` and `fmt` first check the file's name (N1): a name that is not
snake_case stops them before the file is read.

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
  "usage: buttermilk ast <file>\n       buttermilk check <file>\n       buttermilk ir <file>\n" ++
    "       buttermilk test [--update] <file>\n       buttermilk review <file>\n       buttermilk fmt <file>\n       buttermilk lsp"

/-- The file name in a path: `examples/points.bm` gives `points.bm`. -/
def fileNameOf (path : String) : String := (System.FilePath.mk path).fileName.getD path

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

/-- Read the file and the files it imports, run the command on them, and print
what it says. -/
def runProgram (command : String → String → List (String × String) → Outcome) (path : String) :
    IO UInt32 := do
  match ← (IO.FS.readFile path).toBaseIO with
  | .error e =>
    IO.eprintln s!"error: cannot read `{path}`: {cannotRead e}"
    pure 1
  | .ok text =>
    let sources ← loadSources ((System.FilePath.mk path).parent.getD ".") text
    let outcome := command (fileNameOf path) text sources
    unless outcome.stdout.isEmpty do IO.println outcome.stdout
    unless outcome.stderr.isEmpty do IO.eprintln outcome.stderr
    pure outcome.exit

/-- Format the file in place. It is written only when its layout changes; a file that
cannot be read is left as it is, and its reading error printed. -/
def fmt (path : String) : IO UInt32 := do
  if let some outcome := fileNameOutcome? (fileNameOf path) then
    IO.eprintln outcome.stderr
    return outcome.exit
  match ← (IO.FS.readFile path).toBaseIO with
  | .error e =>
    IO.eprintln s!"error: cannot read `{path}`: {cannotRead e}"
    pure 1
  | .ok text =>
    match format text with
    | .error e =>
      IO.eprintln e.render
      pure 1
    | .ok formatted =>
      if formatted == text then pure 0
      else
        match ← (IO.FS.writeFile path formatted).toBaseIO with
        | .ok () => pure 0
        | .error e =>
          IO.eprintln s!"error: cannot write `{path}`: {cannotRead e}"
          pure 1

/-- The snapshot folder of a program, next to it. -/
def snapshotPath (path : String) : System.FilePath :=
  ((System.FilePath.mk path).parent.getD ".") / snapshotFolder (fileNameOf path)

/-- The snapshot files in a folder, by test, when the folder exists. -/
def readSnapshots (folder : System.FilePath) : IO (Option (List (String × String))) := do
  match ← (folder.readDir).toBaseIO with
  | .error _ => pure none
  | .ok entries =>
    let mut kept := []
    for entry in entries do
      if entry.path.extension == some "snapshot" then
        if let some test := entry.path.fileStem then
          kept := kept ++ [(test, ← IO.FS.readFile entry.path)]
    pure (some (kept.mergeSort fun a b => a.1 ≤ b.1))

/-- Write a test's snapshot files and remove those of tests that are gone. -/
def writeSnapshots (folder : System.FilePath) (update : SnapshotUpdate) : IO Unit := do
  IO.FS.createDirAll folder
  for (test, text) in update.write do
    IO.FS.writeFile (folder / snapshotFile test) text
  for test in update.remove do
    IO.FS.removeFile (folder / snapshotFile test)

/-- `buttermilk test`: compare the tests' recordings with their snapshot files; with
`update`, write the snapshot files from them. -/
def test (update : Bool) (path : String) : IO UInt32 := do
  match ← (IO.FS.readFile path).toBaseIO with
  | .error e =>
    IO.eprintln s!"error: cannot read `{path}`: {cannotRead e}"
    pure 1
  | .ok text =>
    let sources ← loadSources ((System.FilePath.mk path).parent.getD ".") text
    let folder := snapshotPath path
    let kept ← readSnapshots folder
    let outcome ← if update then
        match updateCommand (fileNameOf path) text sources (kept.getD []) with
        | .error outcome => pure outcome
        | .ok change =>
          match ← (writeSnapshots folder change).toBaseIO with
          | .ok () => pure change.said
          | .error e => pure { stdout := "", stderr := s!"error: cannot write `{folder}`: {cannotRead e}", exit := 1 }
      else pure (testCommand (fileNameOf path) text sources kept)
    unless outcome.stdout.isEmpty do IO.println outcome.stdout
    unless outcome.stderr.isEmpty do IO.eprintln outcome.stderr
    pure outcome.exit

def main (args : List String) : IO UInt32 := do
  match args with
  | ["ast", path] => run astCommand path
  | ["check", path] => runProgram (fun n t s => checkCommand n t s) path
  | ["ir", path] => runProgram (fun n t s => irCommand n t s) path
  | ["fmt", path] => fmt path
  | ["review", path] => runProgram (fun n t s => reviewCommand n t s) path
  | ["test", path] => test false path
  | ["test", "--update", path] => test true path
  | ["lsp"] => ButtermilkLsp.serve
  | _ =>
    IO.eprintln usage
    pure 1
