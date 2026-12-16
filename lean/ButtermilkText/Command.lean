import Buttermilk.Check
import ButtermilkText.Parse
import ButtermilkText.IRJson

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

-- #region commands
/-- `buttermilk ast`: the AST, or the reading error that stops it. -/
def astCommand (text : String) : Outcome :=
  match parse text with
  | .ok file => { stdout := toString (repr file), stderr := "", exit := 0 }
  | .error e => { stdout := "", stderr := e.render, exit := 1 }

/-- `buttermilk check`: nothing when the file is valid; otherwise the reading error
that stops it, or every rule error, in the order `check` gives them. -/
def checkCommand (text : String) : Outcome :=
  match parse text with
  | .error e => { stdout := "", stderr := e.render, exit := 1 }
  | .ok file =>
    match check file with
    | [] => { stdout := "", stderr := "", exit := 0 }
    | errors => { stdout := "", stderr := renderAll errors, exit := 1 }
/-- `buttermilk ir`: the file's IR as JSON, when it is valid; otherwise what
`buttermilk check` prints. -/
def irCommand (text : String) : Outcome :=
  match parse text with
  | .error e => { stdout := "", stderr := e.render, exit := 1 }
  | .ok file =>
    match check file with
    | [] => { stdout := (programJson (IR.lower file)).pretty, stderr := "", exit := 0 }
    | errors => { stdout := "", stderr := renderAll errors, exit := 1 }
-- #endregion commands

end ButtermilkText
