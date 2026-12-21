import ButtermilkText.Command
import ButtermilkTest.Verification

namespace ButtermilkTest.ReporterBackfillPages

open Buttermilk ButtermilkText
open ButtermilkTest.Verification (ids)

private def source : String := include_str "../../targets/conformance/Reporter/backfill_pages.bm"

#guard (checkCommand "backfill_pages.bm" source).exit == 0

#guard ids (source.replace "calls(Backfill) == 0 when initial.checkpoint == missingCheckpoint"
  "calls(Backfill) == 1 when initial.checkpoint == missingCheckpoint") == ["K5"]
#guard ids (source.replace "calls(Backfill.publishImport) == 1 when initial.checkpoint == readyToPublish"
  "calls(Backfill.publishImport) == 0 when initial.checkpoint == readyToPublish") == ["K5"]
#guard ids (source.replace "calls(Backfill) == 1 when initial.checkpoint == readyToPublish"
  "calls(Backfill) == 0 when initial.checkpoint == readyToPublish") == ["K5"]

#guard (checkCommand "backfill_pages.bm" (source.replace
  "Backfill.fetchCommitPage(reply.updated, reply.updated.checkpoint.next)"
  "Backfill.fetchCommitPage(reply.updated, reply.updated.checkpoint.unwritten)")).exit != 0
#guard (checkCommand "backfill_pages.bm" (source.replace
  "Backfill.saveCheckpoint(lease, fetched.page)"
  "Backfill.saveCheckpoint(lease, fetched.page)\n                let _: LeaseWrite = Backfill.saveCheckpoint(lease, fetched.page)")).exit != 0

#guard (checkCommand "backfill_pages.bm" (source.replace
  "when reply == leaseSaved and reply.updated.checkpoint == paging"
  "when reply.updated.checkpoint == paging and reply == leaseSaved")).exit == 0

#guard ids (source.replace "Backfill.saveCheckpoint(lease, fetched.page)"
  "Backfill.saveCheckpoint(initial, fetched.page)") == ["K5"]
#guard ids (source.replace "Backfill.recoverPinnedTip(lease)"
  "Backfill.recoverPinnedTip(initial)") == ["K5", "K5"]
#guard ids (source.replace "incrementalHistory => finished(disposition = acknowledge)"
  "incrementalHistory => finished(disposition = retrySave)") == ["K5"]
#guard ids (source.replace "when reply == tipUnavailable and request.lease.base == fullHistory"
  "when request.lease.base == fullHistory and reply == tipUnavailable") == []
#guard ids (source.replace "Backfill.restartImport(lease, recovered.pin)"
  "Backfill.restartImport(initial, recovered.pin)") == ["K5"]
#guard ids (source.replace "let restarted: LeaseWrite = Backfill.restartImport(lease, recovered.pin)"
  ("let wrongPin: PinnedTip = \"old-pin\"\n" ++
   "let restartPin: PinnedTip = match checkpoint {\n" ++
   "  paging => wrongPin\n" ++
   "  readyToPublish => recovered.pin\n" ++
   "  missingCheckpoint => recovered.pin\n" ++
   "}\n" ++
   "let restarted: LeaseWrite = Backfill.restartImport(lease, restartPin)")) == ["K5"]

private def retrySource : String := include_str "../../targets/conformance/Reporter/page_retry.bm"

#guard ids retrySource == []
#guard ids (retrySource.replace "tipUnavailable => finished(result = tipUnavailable)"
  "tipUnavailable => finished(result = readStopped)") == ["K5"]
#guard ids (retrySource.replace "readStopped => finished(result = readStopped)"
  "readStopped => finished(result = tipUnavailable)") == ["K5"]
#guard ids (retrySource.replace "blocked => installationBlocked" "blocked => readStopped") == ["K5"]
#guard ids (retrySource.replace "rejected => renewalRejected" "rejected => readStopped") == ["K5"]
#guard ids (retrySource.replace "let renewal: LeaseRenewal = PageRequests.renewLease(attempt)"
  ("let firstAttempt: AttemptIndex = 0\n" ++
   "let renewal: LeaseRenewal = PageRequests.renewLease(firstAttempt)")) == ["K5"]

/-- Record which lease snapshot guards each call, and the page URL or payload when present. -/
private def effect (call : Call) : String :=
  match call.arguments with
  | .parts fields :: rest =>
    let snapshot := (fields.lookup "snapshot").map Result.show |>.getD "missing snapshot"
    s!"{call.operation} {snapshot}" ++ String.join (rest.map fun arg => " " ++ arg.show)
  | _ => "missing lease"

/-- A passing case records the exact effect sequence and the returned delivery disposition. -/
private def observes (program : IR.Program) (name disposition : String) (calls : List String) : Bool :=
  match program.tests.find? (·.name == name) with
  | none => false
  | some test =>
    match IR.runTestIR program [] [] test.steps test.call with
    | none => false
    | some run => run.returns.show == disposition && run.calls.map effect == calls

private def firstPage := ["fetchCommitPage \"guard-0\" \"first\"", "saveCheckpoint \"guard-0\" \"page-1\""]
private def secondPage := ["fetchCommitPage \"guard-1\" \"second\"", "saveCheckpoint \"guard-1\" \"page-2\""]
private def publish := ["publishImport \"guard-2\""]
private def recovery := ["fetchCommitPage \"guard-0\" \"first\"", "recoverPinnedTip \"guard-0\""]
private def restart := recovery ++ ["restartImport \"guard-0\" \"new-pin\""]

#guard match parseProgram source with
  | .ok file =>
    let p := IR.lowerSource "backfill_pages.bm" file
    observes p "usesNewLeaseOnEachPage" "acknowledge" (firstPage ++ secondPage) &&
    observes p "publishesAfterFinalPage" "acknowledge" (firstPage ++ secondPage ++ publish) &&
    observes p "stoppedReadKeepsLastSave" "acknowledge" (firstPage ++ ["fetchCommitPage \"guard-1\" \"second\""]) &&
    observes p "saveRejectionRetriesWithoutReadingMore" "retrySave" firstPage &&
    observes p "restartUsesReplacementLease" "acknowledge"
      (restart ++ ["fetchCommitPage \"restart-1\" \"replacement\"", "saveCheckpoint \"restart-1\" \"replacement-page\""] ++ publish) &&
    observes p "restartRejectionRetries" "retryRestart" restart &&
    observes p "doesNotRestartAnIncrementalImport" "acknowledge" ["fetchCommitPage \"delta-0\" \"first\""] &&
    observes p "keepsLeaseWhenRecoveryStops" "acknowledge" recovery &&
    observes p "publicationRejectionRetries" "retryPublish" publish &&
    observes p "hasNothingToFetchWithoutCheckpoint" "acknowledge" [] &&
    observes p "emptyBudgetKeepsCheckpoint" "acknowledge" []
  | .error _ => false

end ButtermilkTest.ReporterBackfillPages
