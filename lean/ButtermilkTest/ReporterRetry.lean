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
      ("readsRecordedState", state 5 "waitingAfterFirstFailure" 105),
      ("fetchSucceedsWithoutWait", "pageFetched(page = \"commits\")"),
      ("fetchSucceedsAfterFirstWait", "pageFetched(page = \"commits\")"),
      ("fetchSucceedsAfterSecondWait", "pageFetched(page = \"commits\")"),
      ("fetchStopsAfterThirdFailure", "transientFailure(observedAt = 135)"),
      ("fetchStopsOnMissingTip", "tipUnavailable"),
      ("fetchStopsAfterNonTransientFailure", "readStopped"),
      ("fetchReportsUnrepresentableDeadline", "deadlineOutsideRange"),
      ("blockedBeforeFirstFetch", "installationBlocked"),
      ("renewalRejectedBeforeFirstFetch", "renewalRejected"),
      ("blockedAfterFirstWait", "installationBlocked"),
      ("renewalRejectedAfterFirstWait", "renewalRejected")]
    traces.map (fun (name, trace) => (name, trace.bind List.getLast?)) ==
      expected.map (fun (name, result) => (name, some ("  returns " ++ result)))
  | .error _ => false

private def access (attempt : Nat) := s!"  PageRequests.mayRequest({attempt})"
private def renewal (attempt : Nat) := s!"  PageRequests.renewLease({attempt})"

private def fetch (attempt : Nat) :=
  [access attempt, renewal attempt, s!"  PageRequests.fetchOnce(\"page-2\", {attempt})"]

private def firstWait := "  PageRequests.waitUntil(100, 105)"
private def secondWait := "  PageRequests.waitUntil(105, 135)"
private def firstRetry := firstWait :: fetch 1
private def secondRetry := secondWait :: fetch 2

#guard match parseProgram source with
  | .ok file =>
    let traces := IR.runTestsIR (IR.lowerSource "page_retry.bm" file)
    let effects := fun name => ((traces.lookup name).join.getD []).filter (·.startsWith "  PageRequests.")
    effects "fetchSucceedsWithoutWait" == fetch 0 &&
    effects "fetchSucceedsAfterFirstWait" == (fetch 0 ++ firstRetry) &&
    effects "fetchSucceedsAfterSecondWait" == (fetch 0 ++ firstRetry ++ secondRetry) &&
    effects "fetchStopsAfterThirdFailure" == (fetch 0 ++ firstRetry ++ secondRetry) &&
    effects "fetchStopsOnMissingTip" == fetch 0 &&
    effects "fetchStopsAfterNonTransientFailure" == (fetch 0 ++ firstRetry) &&
    effects "fetchReportsUnrepresentableDeadline" == fetch 0 &&
    effects "blockedBeforeFirstFetch" == [access 0] &&
    effects "renewalRejectedBeforeFirstFetch" == [access 0, renewal 0] &&
    effects "blockedAfterFirstWait" == (fetch 0 ++ [firstWait, access 1]) &&
    effects "renewalRejectedAfterFirstWait" == (fetch 0 ++ [firstWait, access 1, renewal 1])
  | .error _ => false

end ButtermilkTest.ReporterRetry
