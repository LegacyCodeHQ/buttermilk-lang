import ButtermilkTest.Verification

namespace ButtermilkTest.Verification

-- A tag check exposes the field to the rest of the guard. The head
-- mismatch still forces deferral when the preceding base check falls through.
private def guardedComparison :=
  "type Commit: string op Commit: != " ++
  "type Comparison: inconclusive | compared(base: Commit, head: Commit) " ++
  "type Plan: defer | fetch " ++
  "entry fn run(comparison: Comparison, base: Commit, head: Commit): Plan " ++
  "ensures result == defer when comparison == compared and comparison.head != head " ++
  "ensures result == defer when comparison == compared and comparison.base != base " ++
  "{ return match comparison { inconclusive => defer compared => " ++
  "if comparison.base != base { defer } else if comparison.head != head { defer } else { fetch } } } " ++
  "test sample { run(compared(base = \"a\", head = \"b\"), \"a\", \"c\") } " ++
  "test missing { run(inconclusive, \"a\", \"c\") }"

#guard ids guardedComparison == []
#guard ids (guardedComparison.replace "comparison.head != head { defer }" "comparison.head != head { fetch }") == ["K5"]
#guard ids (guardedComparison.replace "comparison.base != base { defer }" "comparison.base != base { fetch }") == ["K5", "K5"]
#guard ids (guardedComparison.replace "comparison == compared and comparison.head != head"
  "comparison.head != head and comparison == compared") == ["K2"]
#guard ids (guardedComparison.replace "comparison == compared and comparison.head != head"
  "comparison == inconclusive and comparison.head != head") == ["K2"]
#guard ids (guardedComparison.replace "comparison == compared and comparison.head != head"
  "comparison.head != head") == ["K2"]

#guard ids ((guardedComparison.replace "op Commit: !=" "op Commit: !=, ==")
  |>.replace "if comparison.head != head { defer } else { fetch }"
    "if comparison.head == head { fetch } else { defer }") == []

end ButtermilkTest.Verification
