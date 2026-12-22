import ButtermilkText.Command
import ButtermilkTest.Verification

namespace ButtermilkTest.ReporterRetry

open Buttermilk ButtermilkText
open ButtermilkTest.Verification (ids)

private def source : String := include_str "../../targets/conformance/Reporter/page_retry.bm"

#guard (checkCommand "page_retry.bm" source).exit == 0

#guard ids (source.replace "if deadline <= observedAt {" "if observedAt <= deadline {") == ["K4"]
#guard ids (source.replace "tipUnavailable => finished(result = tipUnavailable)"
  "tipUnavailable => finished(result = readStopped)") == ["K5"]
#guard ids (source.replace "readStopped => finished(result = readStopped)"
  "readStopped => finished(result = tipUnavailable)") == ["K5"]
#guard ids (source.replace "blocked => installationBlocked" "blocked => readStopped") == ["K5"]
#guard ids (source.replace "rejected => renewalRejected" "rejected => readStopped") == ["K5"]
#guard ids (source.replace "let renewal: LeaseRenewal = PageRequests.renewLease(eligible)"
  ("let firstIndex: AttemptIndex = 0\n" ++
   "let other: PageAttempt = eligibleAttempt(url, firstIndex, deadline, observedAt)\n" ++
   "let renewal: LeaseRenewal = PageRequests.renewLease(other)")) == ["K5", "K5"]
#guard ids (source.replace "let fetched: PageResponse = PageRequests.fetchOnce(eligible)"
  ("let firstIndex: AttemptIndex = 0\n" ++
   "let other: PageAttempt = eligibleAttempt(url, firstIndex, deadline, observedAt)\n" ++
   "let fetched: PageResponse = PageRequests.fetchOnce(other)")) == ["K5"]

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
      ("renewalRejectedAfterFirstWait", "renewalRejected"),
      ("anEarlyClockSampleCannotAuthorizeAFetch", "readStopped"),
      ("rollbackDuringFetchKeepsTheRetrySchedule", "transientFailure(observedAt = 135)")]
    traces.map (fun (name, trace) => (name, trace.bind List.getLast?)) ==
      expected.map (fun (name, result) => (name, some ("  returns " ++ result)))
  | .error _ => false

private def awaitDeadline (deadline : Nat) := s!"  PageRequests.awaitDeadline({deadline})"

private def attemptArgs (index deadline : Nat) :=
  s!"(url = \"page-2\", index = {index}, deadline = {deadline}, observedAt = {deadline})"

private def access (index deadline : Nat) := s!"  PageRequests.mayRequest({attemptArgs index deadline})"
private def renewal (index deadline : Nat) := s!"  PageRequests.renewLease({attemptArgs index deadline})"

private def fetch (index deadline : Nat) :=
  [awaitDeadline deadline, access index deadline, renewal index deadline,
    s!"  PageRequests.fetchOnce({attemptArgs index deadline})"]

private def first := fetch 0 100
private def firstRetry := fetch 1 105
private def secondRetry := fetch 2 135

#guard match parseProgram source with
  | .ok file =>
    let traces := IR.runTestsIR (IR.lowerSource "page_retry.bm" file)
    let effects := fun name => ((traces.lookup name).join.getD []).filter (·.startsWith "  PageRequests.")
    effects "fetchSucceedsWithoutWait" == first &&
    effects "fetchSucceedsAfterFirstWait" == (first ++ firstRetry) &&
    effects "fetchSucceedsAfterSecondWait" == (first ++ firstRetry ++ secondRetry) &&
    effects "fetchStopsAfterThirdFailure" == (first ++ firstRetry ++ secondRetry) &&
    effects "fetchStopsOnMissingTip" == first &&
    effects "fetchStopsAfterNonTransientFailure" == (first ++ firstRetry) &&
    effects "fetchReportsUnrepresentableDeadline" == fetch 0 9007199254740987 &&
    effects "blockedBeforeFirstFetch" == [awaitDeadline 100, access 0 100] &&
    effects "renewalRejectedBeforeFirstFetch" == [awaitDeadline 100, access 0 100, renewal 0 100] &&
    effects "blockedAfterFirstWait" == (first ++ [awaitDeadline 105, access 1 105]) &&
    effects "renewalRejectedAfterFirstWait" == (first ++ [awaitDeadline 105, access 1 105, renewal 1 105]) &&
    effects "anEarlyClockSampleCannotAuthorizeAFetch" == [awaitDeadline 100] &&
    effects "rollbackDuringFetchKeepsTheRetrySchedule" == (first ++ firstRetry ++ secondRetry)
  | .error _ => false

end ButtermilkTest.ReporterRetry
