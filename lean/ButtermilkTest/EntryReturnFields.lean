import ButtermilkTest.Verification

namespace ButtermilkTest.Verification

private def guardedPlan :=
  "type Commit: string op Commit: ==, != " ++
  "type Comparison: inconclusive | compared(base: Commit, mergeBase: Commit) " ++
  "platform Plans { out type Plan: defer | delta(base: Commit, tip: Commit) | rebuild(tip: Commit) } " ++
  "entry fn plan(comparison: Comparison, base: Commit, tip: Commit): Plan " ++
  "ensures result == delta(base = base, tip = tip) when comparison == compared and comparison.base == base and comparison.mergeBase == base " ++
  "ensures result == rebuild(tip = tip) when comparison == compared and comparison.base == base and comparison.mergeBase != base " ++
  "{ return match comparison { inconclusive => defer compared => " ++
  "if comparison.base != base { defer } else if comparison.mergeBase == base { delta(base = base, tip = tip) } " ++
  "else { rebuild(tip = tip) } } } " ++
  "test sample { plan(compared(base = \"a\", mergeBase = \"b\"), \"a\", \"c\") } " ++
  "test missing { plan(inconclusive, \"a\", \"c\") }"

#guard ids guardedPlan == []
#guard ids (guardedPlan.replace "{ delta(base = base, tip = tip) }" "{ delta(base = tip, tip = base) }") == ["K5"]
#guard ids (guardedPlan.replace "else { rebuild(tip = tip) }" "else { rebuild(tip = base) }") == ["K5"]
#guard ids (guardedPlan.replace "comparison.mergeBase != base" "comparison.mergeBase == base") == ["K5"]
#guard ids (guardedPlan.replace "ensures result == rebuild(tip = tip)" "ensures result == rebuild(tip = missing)") == ["K2"]

end ButtermilkTest.Verification
