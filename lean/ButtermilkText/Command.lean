import Buttermilk.Check
import Buttermilk.MatchLower
import Buttermilk.TestRun
import Buttermilk.FileName
import ButtermilkText.Parse
import ButtermilkText.IRJson
import ButtermilkText.Program

/-!
# What the commands say

Each `buttermilk` command, from a file's text to what it prints and its exit code,
kept apart from reading the file so that tests can check it. `Main.lean` reads the
file and prints this.
-/

namespace ButtermilkText

open Buttermilk

/-- What a command prints, and its exit code. -/
structure Outcome where
  stdout : String
  stderr : String
  exit : UInt32
  deriving DecidableEq, Repr

/-- Errors printed one after another, a blank line between them. -/
def renderAll (errors : List Error) : String :=
  "\n\n".intercalate (errors.map Error.render)

-- #region file-name
/-- A file name's stem: `my_points.bm` gives `my_points`. -/
def stemOf (name : String) : String := (System.FilePath.mk name).fileStem.getD name

/-- N1 before anything else: a file whose name is not snake_case is not read. -/
def fileNameOutcome? (name : String) : Option Outcome :=
  match fileNameErrors (stemOf name) with
  | [] => none
  | errors => some { stdout := "", stderr := renderAll errors, exit := 1 }
-- #endregion file-name

-- #region commands
/-- `buttermilk ast`: the AST, or the reading error that stops it. -/
def astCommand (text : String) : Outcome :=
  match parseProgram text with
  | .ok file => { stdout := toString (repr file), stderr := "", exit := 0 }
  | .error e => { stdout := "", stderr := e.render, exit := 1 }

/-- `buttermilk check`: nothing when the file is valid; otherwise its name's error
(N1), or the reading error that stops it, or every rule error, in the order `check`
gives them. `name` is the file's name, such as `points.bm`. -/
def checkCommand (name text : String) (sources : List (String × String) := []) : Outcome :=
  if let some outcome := fileNameOutcome? name then outcome else
  match readProgram text sources with
  | .error errors => { stdout := "", stderr := renderAll errors, exit := 1 }
  | .ok program =>
    match program.errors with
    | [] => { stdout := "", stderr := "", exit := 0 }
    | errors => { stdout := "", stderr := renderAll errors, exit := 1 }
/-- `buttermilk ir`: the file's IR as JSON, when it is valid; otherwise what
`buttermilk check` prints. -/
def irCommand (name text : String) (sources : List (String × String) := []) : Outcome :=
  if let some outcome := fileNameOutcome? name then outcome else
  match readProgram text sources with
  | .error errors => { stdout := "", stderr := renderAll errors, exit := 1 }
  | .ok program =>
    match program.errors with
    | [] =>
      let main := stemOf name
      let file := program.forIR
      let ir := withAppendHelpers file (IR.lowerSource name file)
      { stdout := (programJson ir (program.fileOf main) (program.files main)).pretty,
        stderr := "", exit := 0 }
    | errors => { stdout := "", stderr := renderAll errors, exit := 1 }
-- #endregion commands

-- #region snapshots
/-- A test's recording: its name and the lines the reference records for it. -/
abbrev Recording := String × List String

/-- The folder of a program's snapshots, next to it: `autopush.bm` keeps each test's
in `snapshots/autopush/<test>.snapshot` (notebook: reference/tests#snapshots). -/
def snapshotFolder (name : String) : String := s!"snapshots/{stemOf name}"

/-- A test's snapshot file in its program's folder. -/
def snapshotFile (test : String) : String := s!"{test}.snapshot"

/-- Each test's recording, as the reference runner makes it; or what
`buttermilk check` prints, when the file is not valid. -/
def recordings (name text : String) (sources : List (String × String)) : Except Outcome (List Recording) :=
  if let some outcome := fileNameOutcome? name then .error outcome else
  match readProgram text sources with
  | .error errors => .error { stdout := "", stderr := renderAll errors, exit := 1 }
  | .ok program =>
    match program.errors with
    | [] =>
      let runs := IR.runTestsIR (IR.lowerSource name program.forIR)
      match runs.find? (·.2.isNone) with
      | some (test, _) => .error { stdout := "", stderr := s!"error: the test `{test}` does not run", exit := 1 }
      | none => .ok (runs.filterMap fun (test, lines) => lines.map (test, ·))
    | errors => .error { stdout := "", stderr := renderAll errors, exit := 1 }

/-- A snapshot file's text: the test's recording, a line each. -/
def snapshotText (lines : List String) : String := String.join (lines.map (· ++ "\n"))

/-- The recording a snapshot file holds, by the test its file is named for. -/
def readSnapshot (test text : String) : Recording := (test, (text.splitOn "\n").filter (· ≠ ""))

/-- How much of a changed line is kept on each side of what changed. -/
def spanContext : Nat := 40

/-- The part of two versions of a line that differs, with a little of what they
share around it; `…` stands for the rest. -/
def changedSpan (a b : String) : String × String :=
  let a := (a.dropWhile Char.isWhitespace).toString.toList
  let b := (b.dropWhile Char.isWhitespace).toString.toList
  let rec common : List Char → List Char → Nat
    | x :: xs, y :: ys => if x == y then common xs ys + 1 else 0
    | _, _ => 0
  let front := common a b
  let back := min (common a.reverse b.reverse) (min a.length b.length - front)
  let start := front - min front spanContext
  let cut := fun (l : List Char) =>
    let stop := min l.length (l.length - back + spanContext)
    (if start > 0 then "…" else "") ++ String.ofList ((l.take stop).drop start) ++
      (if stop < l.length then "…" else "")
  (cut a, cut b)

/-- The lines that differ between two recordings of one test: the lines the
snapshot has, `-`, and those the test now records, `+`, between what they share at
their start and at their end. -/
def lineDiff (expected actual : List String) : List String :=
  let rec common : List String → List String → Nat
    | a :: as, b :: bs => if a == b then common as bs + 1 else 0
    | _, _ => 0
  let front := common expected actual
  let back := common (expected.drop front).reverse (actual.drop front).reverse
  let middle := fun (l : List String) => (l.drop front).take (l.length - front - back)
  let was := middle expected
  let now := middle actual
  if was.length == now.length then
    (was.zip now).flatMap fun (a, b) =>
      let (a', b') := changedSpan a b
      ["  - " ++ a', "  + " ++ b']
  else
    let shown := fun (mark : String) (l : String) => mark ++ (l.dropWhile Char.isWhitespace).toString
    was.map (shown "  - ") ++ now.map (shown "  + ")

/-- How the recordings differ from a snapshot: a test that records something else,
a test the snapshot does not have, and one the file no longer has. -/
def snapshotDifferences (recorded kept : List Recording) : List String :=
  (recorded.filterMap fun (test, lines) =>
    match kept.lookup test with
    | none => some s!"test `{test}` has no snapshot"
    | some was => if was == lines then none
      else some (s!"test `{test}` differs from its snapshot:\n" ++ "\n".intercalate (lineDiff was lines))) ++
  (kept.filterMap fun (test, _) =>
    if (recorded.lookup test).isSome then none else some s!"test `{test}` has a snapshot but is no longer in the file")

/-- `buttermilk test`: each test's recording, compared with the one kept in its
snapshot file, `kept` the snapshot folder's files when it exists, by test. It
prints nothing when every test records what its snapshot has; otherwise each
difference. -/
def compareRecordings (name : String) (recorded : List Recording)
    (kept : Option (List (String × String))) : Outcome :=
  let folder := snapshotFolder name
  let review := s!"review the recordings, then run `buttermilk test --update {name}` to keep them in `{folder}`"
  match kept with
  | none => { stdout := "", stderr := s!"error: `{folder}` does not exist: {review}", exit := 1 }
  | some files =>
    match snapshotDifferences recorded (files.map fun (test, text) => readSnapshot test text) with
    | [] => { stdout := "", stderr := "", exit := 0 }
    | differences =>
      { stdout := "", stderr := "\n\n".intercalate differences ++ s!"\n\nif the change is meant: {review}", exit := 1 }

def testCommand (name text : String) (sources : List (String × String))
    (kept : Option (List (String × String))) : Outcome :=
  match recordings name text sources with
  | .error outcome => outcome
  | .ok recorded =>
    compareRecordings name recorded kept

/-- What `buttermilk test --update` says it changed: the tests it recorded for the
first time, those whose recordings changed, and those it dropped, by name. -/
def updateSummary (file : String) (recorded kept : List Recording) : String :=
  let names := fun (tests : List String) => ", ".intercalate (tests.map (s!"`{·}`"))
  let added := recorded.filter (fun (t, _) => (kept.lookup t).isNone) |>.map (·.1)
  let changed := recorded.filter (fun (t, lines) => match kept.lookup t with
    | some was => was != lines | none => false) |>.map (·.1)
  let dropped := kept.filter (fun (t, _) => (recorded.lookup t).isNone) |>.map (·.1)
  let parts :=
    (if added.isEmpty then [] else [s!"recorded {names added}"]) ++
    (if changed.isEmpty then [] else [s!"changed {names changed}"]) ++
    (if dropped.isEmpty then [] else [s!"dropped {names dropped}"])
  if parts.isEmpty then "" else s!"{file}: " ++ "; ".intercalate parts

/-- What `buttermilk test --update` does to a program's snapshot folder: each test's
file to write, by test, and the files of tests the program no longer has to
remove. -/
structure SnapshotUpdate where
  write : List (String × String)
  remove : List String
  said : Outcome

/-- `buttermilk test --update`, given the snapshot folder's files by test: what to
write and remove, and what changed; or what `buttermilk check` prints. -/
def updateCommand (name text : String) (sources : List (String × String))
    (kept : List (String × String)) : Except Outcome SnapshotUpdate := do
  let recorded ← recordings name text sources
  let was := kept.map fun (test, text) => readSnapshot test text
  return {
    write := recorded.map fun (test, lines) => (test, snapshotText lines)
    remove := (was.filter fun (test, _) => (recorded.lookup test).isNone).map (·.1)
    said := { stdout := updateSummary (snapshotFolder name) recorded was, stderr := "", exit := 0 } }
-- #endregion snapshots

-- #region review
/-- `buttermilk review`: each assumption of a platform's operation, which nothing can
check, with where it is declared; nothing when no operation assumes anything. Each
target's `review.md` names the implementation's file and method to read (notebook:
reference/promises). -/
def reviewCommand (name text : String) (sources : List (String × String) := []) : Outcome :=
  if let some outcome := fileNameOutcome? name then outcome else
  match readProgram text sources with
  | .error errors => { stdout := "", stderr := renderAll errors, exit := 1 }
  | .ok program =>
    match program.errors with
    | [] =>
      let file := program.combined program.main
      let items := file.contracts.flatMap fun c => c.ops.flatMap fun o => o.assumes.map fun a =>
        s!"{c.name.text}.{o.name.text} ({name}:{a.keyword.line}): {a.text}"
      { stdout := "\n".intercalate items, stderr := "", exit := 0 }
    | errors => { stdout := "", stderr := renderAll errors, exit := 1 }
-- #endregion review

end ButtermilkText
