import ButtermilkText.Command

namespace ButtermilkTest.Sets

open Buttermilk ButtermilkText

private def source := include_str "../../targets/conformance/examples/driver_set.bm"
private def checked (text : String) := checkCommand "driver_set.bm" text

#guard (checked source).exit == 0
#guard (checked (source.replace "[\"lin\", \"noor\"]" "[\"lin\", \"lin\"]")).stderr.startsWith "error[L11]"
#guard (checked (source.replace "withdraw([\"lin\"], \"lin\")" "withdraw([], \"lin\")")).stderr.startsWith "error[L2]"
#guard (checked (source.replace "fn (eligible: NonEmptyEligibleDrivers)" "fn (eligible: EligibleDrivers)")).exit != 0
#guard (checked (source.replace "op EligibleDrivers: ==" "op EligibleDrivers: first, ==")).exit != 0

#guard match parseProgram source with
  | .ok file =>
    (IR.runTestsIR (IR.lowerSource "driver_set.bm" file)).map (fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns driverNotEligible", some "  returns driverWithdrawn(remaining = [\"noor\"])",
       some "  returns lastEligibleDriverWithdrawn"]
  | .error _ => false

end ButtermilkTest.Sets
