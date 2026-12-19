import Buttermilk.Precondition

/-! Diagnose zero divisors found in the verification scope before lowering. -/

namespace Buttermilk.Verification

private def definitelyZero (file : File) (scope : Scope) (records : RecordScope) : Value → Bool
  | .path root [] =>
    let bounds := match scope.lookup root.text with
      | some known => known
      | none => do
        let decl ← file.values.find? (fun (value : ValueDecl) => value.name.text == root.text)
        let .known b := estimateCall file scope decl.type.text (.path root []) | none
        some b
    match bounds with
    | some b => b.lo == 0 && b.hi == 0
    | none => false
  | .path root [field] =>
    match records root.text field with
    | .known b => b.lo == 0 && b.hi == 0
    | _ => false
  | _ => false

def divisionChecks (file : File) : List Error :=
  walkFileValues file fun scope records _ value =>
    match value with
    | .binary op _ divisor =>
      if op.op == .divide && definitelyZero file scope records divisor then [{
        id := .O11, position := op.position, found := .text "/",
        message := "division by zero", fix := "use a nonzero divisor" }]
      else []
    | _ => []

end Buttermilk.Verification
