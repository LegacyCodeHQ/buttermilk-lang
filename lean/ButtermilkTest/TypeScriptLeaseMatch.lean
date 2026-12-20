import Buttermilk.MatchLower
import Buttermilk.TypeScriptLeaseMatch
import ButtermilkText.Parse

open Buttermilk Buttermilk.TypeScriptLeaseMatch

private def source := include_str "../../targets/conformance/examples/lease_match.bm"

-- Check the shape of the function actually lowered from the conformance fixture.
#guard match ButtermilkText.parseProgram source with
  | .error _ => false
  | .ok file =>
    let p := IR.lowerSource "lease_match.bm" file
    match p.functions.find? (·.name == "readLease") with
    | none => false
    | some f =>
      f.entry && f.params == [("lease", "Lease")] && f.needs == ["Console"] &&
        f.result == "LeaseView" && reprStr f.steps == reprStr steps &&
        reprStr f.returnValue == reprStr returnValue
