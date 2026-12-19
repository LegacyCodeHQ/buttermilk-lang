import Buttermilk.MatchLower
import ButtermilkText.Command

namespace ButtermilkTest.ReporterPlan

open Buttermilk

private def planSource : String := include_str "../../targets/conformance/Reporter/plan_refresh.bm"

#guard (ButtermilkText.checkCommand "plan_refresh.bm" planSource).exit == 0

-- These are the decisions of Reporter's TypeScript planner for the same cases.
#guard match ButtermilkText.parseProgram planSource with
  | .ok file =>
    let records := IR.runTestsIR (IR.lowerSource "plan_refresh.bm" file)
    let hasNoPlatformCalls := records.all fun (_, record) => (record.map List.length) == some 3
    let results := records.map fun (name, record) =>
      (name, record.bind List.getLast?)
    hasNoPlatformCalls && results == [
      ("inconclusiveComparison", some "  returns defer"),
      ("comparisonForDifferentBase", some "  returns defer"),
      ("comparisonForDifferentHead", some "  returns defer"),
      ("publishedTipIsMergeBase", some "  returns fetchDelta(base = \"a\", head = \"b\")"),
      ("publishedTipIsNotMergeBase", some "  returns rebuild(head = \"b\")")]
  | .error _ => false

end ButtermilkTest.ReporterPlan
