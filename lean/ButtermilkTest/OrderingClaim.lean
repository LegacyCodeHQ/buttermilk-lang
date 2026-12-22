import ButtermilkTest.Verification

namespace ButtermilkTest.OrderingClaim

open ButtermilkText
open ButtermilkTest.Verification (ids)

private def conditional := "
type Time: long
type Decision: eligible | tooEarly
op Time: <
fn beforeDeadline(deadline: Time, observed: Time): Decision
  ensures result != eligible when observed < deadline
{
  return if observed < deadline { tooEarly } else { eligible }
}
entry fn run(deadline: Time, observed: Time): Decision {
  return beforeDeadline(deadline, observed)
}"

#guard ids conditional == []
#guard ids (conditional.replace "{ tooEarly } else { eligible }" "{ eligible } else { tooEarly }") == ["K5"]
#guard ids (conditional.replace "when observed < deadline" "when observed <= deadline") == ["K5"]
#guard ids (conditional.replace "when observed < deadline" "when deadline > observed") == []

private def sameSlot := "
type Slot: long
op Slot: <
type Phase: ready | deferred
type Retry: (slot: Slot, phase: Phase)
type Decision: allowed | blocked
fn mayAttempt(retry: Retry, slot: Slot): Decision
  ensures result != allowed when slot == retry.slot and retry.phase == deferred
{
  return if slot < retry.slot {
    blocked
  } else if retry.slot < slot {
    allowed
  } else {
    let phase: Phase = retry.phase
    match phase {
      ready => allowed
      deferred => blocked
    }
  }
}
entry fn run(retry: Retry, slot: Slot): Decision { return mayAttempt(retry, slot) }"

#guard ids sameSlot == []
#guard ids (sameSlot.replace "slot == retry.slot and retry.phase == deferred"
  "retry.phase == deferred and retry.slot == slot") == []
#guard ids (sameSlot.replace "deferred => blocked" "deferred => allowed") == ["K5"]
#guard ids (sameSlot.replace "retry.phase == deferred" "retry.phase == ready") == ["K5"]
#guard ids (sameSlot.replace "slot == retry.slot and " "") == ["K5"]
#guard ids (sameSlot.replace "match phase {"
  "let current: Phase = if slot < retry.slot { phase } else { ready } match current {") == ["K5"]

private def recovery : String := include_str "../../targets/conformance/Reporter/recovery_policy.bm"
private def retry : String := include_str "../../targets/conformance/Reporter/page_retry.bm"

#guard (checkCommand "recovery_policy.bm" recovery [("page_retry", retry)]).exit == 0
#guard (checkCommand "recovery_policy.bm"
  (recovery.replace "else if now < retry.earliestAttempt {\n    blocked"
    "else if now < retry.earliestAttempt {\n    allowed") [("page_retry", retry)]).stderr.startsWith "error[K5]"

#guard (checkCommand "recovery_policy.bm"
  (recovery.replace "deferred => blocked" "deferred => allowed")
  [("page_retry", retry)]).stderr.startsWith "error[K5]"

private def laterGuard := "retry.slot < slot and retry.earliestAttempt <= now"

#guard (checkCommand "recovery_policy.bm"
  (recovery.replace laterGuard "retry.earliestAttempt <= now and retry.slot < slot")
  [("page_retry", retry)]).exit == 0

#guard (checkCommand "recovery_policy.bm"
  (recovery.replace laterGuard "retry.slot < slot")
  [("page_retry", retry)]).stderr.startsWith "error[K5]"

#guard (checkCommand "recovery_policy.bm"
  (recovery.replace laterGuard "retry.earliestAttempt <= now")
  [("page_retry", retry)]).stderr.startsWith "error[K5]"

private def keepsDeferredInLaterSlot := recovery.replace "else if retry.slot < slot {\n    allowed"
  ("else if retry.slot < slot {\n" ++
   "    let phase: RetryPhase = retry.phase\n" ++
   "    match phase {\n" ++
   "      ready => allowed\n" ++
   "      waitingAfterFirstFailure => allowed\n" ++
   "      waitingAfterSecondFailure => allowed\n" ++
   "      deferred => blocked\n" ++
   "    }")

#guard (checkCommand "recovery_policy.bm" keepsDeferredInLaterSlot
  [("page_retry", retry)]).stderr.startsWith "error[K5]"

end ButtermilkTest.OrderingClaim
