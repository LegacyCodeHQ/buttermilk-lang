import Buttermilk

/-!
# The other rules' errors

A test of one rule checks a small file, which often declares what nothing uses. It
compares only the errors of the rules other than U1–U11; the tests of U1–U11 are
in `Unused.lean`.
-/

namespace ButtermilkTest

open Buttermilk

/-- Whether an error is for something nothing uses (U1–U11, U13). -/
def isUnused : ErrorId → Bool
  | .U1 | .U2 | .U3 | .U4 | .U5 | .U6 | .U7 | .U8 | .U9 | .U10 | .U11 | .U13 => true
  | _ => false

/-- The text, with `ExitCode` declared after it, in `platform Process`, when it names
`ExitCode` and declares no `Process`: positions in the text do not move. -/
def withProcess (text : String) : String :=
  if (text.splitOn "ExitCode").length > 1 && (text.splitOn "platform Process").length == 1 then
    text ++ "\nplatform Process {\n  out type ExitCode: int\n}\n"
  else text

/-- The checker's errors, without U1–U11 and U13. -/
def ruleErrors (file : File) : List Error := (check file).filter fun e => !isUnused e.id

end ButtermilkTest
