import ButtermilkText.Command

namespace ButtermilkTest.ReporterRetry

open Buttermilk ButtermilkText

private def source : String := include_str "../../targets/conformance/examples/page_retry.bm"

#guard (checkCommand "page_retry.bm" source).exit == 0

private def state (slot : Nat) (phase : String) (earliestAttempt : Nat) : String :=
  s!"(slot = {slot}, phase = {phase}, earliestAttempt = {earliestAttempt})"

private def recorded (slot : Nat) (phase : String) (earliestAttempt : Nat) : String :=
  s!"recorded(state = {state slot phase earliestAttempt})"

-- A trace checks the full returned state, including the unchanged fields
-- in a blocked attempt and the updated slot when the sequence restarts.
#guard match parseProgram source with
  | .ok file =>
    let traces := IR.runTestsIR (IR.lowerSource "page_retry.bm" file)
    let expected := [
      ("firstFailureWaitsFiveSeconds", recorded 5 "waitingAfterFirstFailure" 2200000005),
      ("secondFailureWaitsThirtySeconds", recorded 5 "waitingAfterSecondFailure" 135),
      ("thirdFailureDefers", recorded 5 "deferred" 135),
      ("sameSlotStaysDeferred", recorded 5 "deferred" 135),
      ("newerSlotResetsDeferredState", recorded 6 "waitingAfterFirstFailure" 145),
      ("ignoresOlderSlot", recorded 5 "ready" 100),
      ("ignoresEarlyFailureInSameSlot", recorded 5 "waitingAfterFirstFailure" 105),
      ("ignoresEarlyFailureInNewerSlot", recorded 5 "waitingAfterFirstFailure" 105),
      ("schedulesAtLatestSafeDeadline", recorded 5 "waitingAfterSecondFailure" 9007199254740991),
      ("reportsFirstDeadlineOutsideRange", "deadlineOutsideRange"),
      ("reportsSecondDeadlineOutsideRange", "deadlineOutsideRange"),
      ("defersWithoutAddingADelay", recorded 5 "deferred" 9007199254740991),
      ("readsRecordedState", state 5 "waitingAfterFirstFailure" 105)]
    traces.map (fun (name, trace) => (name, trace.bind List.getLast?)) ==
      expected.map (fun (name, result) => (name, some ("  returns " ++ result)))
  | .error _ => false

end ButtermilkTest.ReporterRetry
