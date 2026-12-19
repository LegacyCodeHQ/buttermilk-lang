import ButtermilkText.Command

namespace ButtermilkTest.ReporterDeduplication

open Buttermilk ButtermilkText

private def source : String := include_str "../../targets/conformance/Reporter/deduplicate_commits.bm"

private def clock : String := include_str "../../targets/conformance/Reporter/utc_day.bm"

#guard (checkCommand "deduplicate_commits.bm" source [("utc_day", clock)]).exit == 0

private def row (sha : String) (atTime : Nat) :=
  s!"(sha = \"{sha}\", committedAt = {atTime})"

private def deduplicated (commits : List String) :=
  s!"  returns deduplicated(commits = [{String.intercalate ", " commits}])"

#guard match readProgram source [("utc_day", clock)] with
  | .ok file =>
    let traces := IR.runTestsIR (IR.lowerSource "deduplicate_commits.bm" file.forIR)
    let trace := fun name => ((traces.lookup name).join.getD []).drop 2
    let a := row "a" 100
    let b := row "b" 100
    let bLater := row "b" 101
    trace "acceptsEmptyHistory" == [deduplicated []] &&
    trace "keepsFirstAppearanceOrder" == [deduplicated [b, a]] &&
    trace "keepsOneCopyOfAnIdenticalCommit" == [deduplicated [a, bLater]] &&
    trace "rejectsLaterTimestampForSameSha" == ["  returns timestampConflict"] &&
    trace "rejectsEarlierTimestampForSameSha" ==
      ["  returns timestampConflict"]
  | .error _ => false

end ButtermilkTest.ReporterDeduplication
