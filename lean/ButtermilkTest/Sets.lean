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

private def insertion := include_str "../../targets/conformance/examples/set_insertion.bm"

#guard (checked insertion).exit == 0
#guard (checked ((insertion.replace "set<DriverId>" "set<DriverId>+").replace
  "add([], \"maya\")" "add([\"noor\"], \"maya\")")).exit == 0

#guard (checked (insertion.replace "set<DriverId>" "list<DriverId>")).stderr.startsWith "error[F5]"
#guard (checked (insertion.replace "set<DriverId>" "set<DriverId> in 0..<3")).stderr.startsWith "error[F5]"
#guard (checked (insertion.replace "op DriverId: ==" "")).stderr.startsWith "error[O4]"
#guard (checked (insertion.replace "insertItem(eligible, driver)" "insertItem([], driver)")).stderr.startsWith "error[F5]"

#guard match parseProgram insertion with
  | .ok file =>
    (IR.runTestsIR (IR.lowerSource "set_insertion.bm" file)).map (fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns driverAdded(ids = [\"maya\"])", some "  returns driverAdded(ids = [\"lin\", \"maya\"])",
       some "  returns alreadyEligible"]
  | .error _ => false

end ButtermilkTest.Sets
