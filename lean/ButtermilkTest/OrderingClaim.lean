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

private def recovery : String := include_str "../../targets/conformance/Reporter/recovery_policy.bm"
private def retry : String := include_str "../../targets/conformance/Reporter/page_retry.bm"

#guard (checkCommand "recovery_policy.bm" recovery [("page_retry", retry)]).exit == 0
#guard (checkCommand "recovery_policy.bm"
  (recovery.replace "else if now < retry.earliestAttempt {\n    blocked"
    "else if now < retry.earliestAttempt {\n    allowed") [("page_retry", retry)]).stderr.startsWith "error[K5]"

end ButtermilkTest.OrderingClaim
