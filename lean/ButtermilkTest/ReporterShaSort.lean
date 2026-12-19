import ButtermilkText.Command

namespace ButtermilkTest.ReporterShaSort

open Buttermilk ButtermilkText

private def source : String := include_str "../../targets/conformance/Reporter/sort_commits.bm"
private def deduplicate : String := include_str "../../targets/conformance/Reporter/deduplicate_commits.bm"

private def clock : String := include_str "../../targets/conformance/Reporter/utc_day.bm"

private def row (sha : String) (time : Nat) :=
  s!"(sha = \"{sha}\", committedAt = {time})"

private def result (rows : List String) :=
  s!"  returns [{String.intercalate ", " rows}]"

private def compare (left right : String) :=
  s!"  ShaOrdering.compare(\"{left}\", \"{right}\")"

#guard match readProgram source [("deduplicate_commits", deduplicate), ("utc_day", clock)] with
  | .ok file =>
    let traces := IR.runTestsIR (IR.lowerSource "sort_commits.bm" file.forIR)
    let trace := fun name => (traces.lookup name).join.map (·.drop 2)
    trace "sortsEmptyInput" == some [result []] &&
    trace "keepsSingleCommit" == some [result [row "b" 10]] &&
    trace "movesSmallerShaToFront" == some [compare "a" "b", result [row "a" 20, row "b" 10]] &&
    trace "insertsBetweenTwoShas" ==
      some [compare "c" "a", compare "b" "a", compare "b" "c", result [row "a" 30, row "b" 20, row "c" 10]] &&
    trace "keepsAlreadySortedCommits" == some [compare "b" "a", result [row "a" 20, row "b" 10]] &&
    trace "keepsInputOrderForEqualKeys" == some [compare "a" "a", result [row "a" 20, row "a" 10]] &&
    trace "stopsComparingAfterInsertion" ==
      some [compare "b" "a", compare "c" "a", compare "c" "b", compare "0" "a",
        result [row "0" 40, row "a" 30, row "b" 10, row "c" 20]] &&
    file.errors.isEmpty
  | .error _ => false

end ButtermilkTest.ReporterShaSort
