import ButtermilkText.Command

namespace ButtermilkTest.ReporterDeduplication

open Buttermilk ButtermilkText

private def source : String := include_str "../../targets/conformance/examples/deduplicate_commits.bm"

#guard (checkCommand "deduplicate_commits.bm" source).exit == 0

private def row (sha : String) (atTime : Nat) :=
  s!"(sha = \"{sha}\", committedAt = {atTime})"

private def inserted (commits : List String) (commit : String) :=
  s!"  CommitLists.append([{String.intercalate ", " commits}], {commit})"

private def deduplicated (commits : List String) :=
  s!"  returns deduplicated(commits = [{String.intercalate ", " commits}])"

#guard match parseProgram source with
  | .ok file =>
    let traces := IR.runTestsIR (IR.lowerSource "deduplicate_commits.bm" file)
    let trace := fun name => ((traces.lookup name).join.getD []).drop 2
    let a := row "a" 100
    let b := row "b" 100
    let bLater := row "b" 101
    trace "acceptsEmptyHistory" == [deduplicated []] &&
    trace "keepsFirstAppearanceOrder" == [inserted [] b, inserted [b] a, deduplicated [b, a]] &&
    trace "keepsOneCopyOfAnIdenticalCommit" == [inserted [] a, inserted [a] bLater, deduplicated [a, bLater]] &&
    trace "rejectsLaterTimestampForSameSha" == [inserted [] a, "  returns timestampConflict"] &&
    trace "rejectsEarlierTimestampForSameSha" ==
      [inserted [] (row "a" 9007199254740991), "  returns timestampConflict"]
  | .error _ => false

end ButtermilkTest.ReporterDeduplication
