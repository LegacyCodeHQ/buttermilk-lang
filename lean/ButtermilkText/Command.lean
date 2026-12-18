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
      { stdout := (programJson (IR.lowerSource name program.forIR) (program.fileOf main) (program.files main)).pretty,
        stderr := "", exit := 0 }
    | errors => { stdout := "", stderr := renderAll errors, exit := 1 }
-- #endregion commands

end ButtermilkText
