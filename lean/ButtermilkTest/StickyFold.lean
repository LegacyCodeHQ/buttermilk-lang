import ButtermilkTest.Verification
import ButtermilkText.Command

/-! A tag a fold keeps (notebook: reference/verification, K9). -/

namespace ButtermilkTest.Verification

open ButtermilkText

def keptFold := "type DailyCount: long op DailyCount: <= " ++
  "type ActivityDay: (count: DailyCount) type ActivityDays: list<ActivityDay> " ++
  "type MonthMembership: keptRepository | omittedRepository " ++
  "fn stillKept(days: ActivityDays, start: MonthMembership): MonthMembership " ++
  "ensures result == keptRepository when start == keptRepository " ++
  "{ return for day in days with membership = start { " ++
  "if day.count <= 0 { membership } else { keptRepository } } } " ++
  "entry fn run(days: ActivityDays, start: MonthMembership): MonthMembership { return stillKept(days, start) }"

-- Every branch returns the accumulator or the kept tag, for any number of days.
#guard ids keptFold == []
-- A branch that can leave the tag breaks the promise.
#guard ids (keptFold.replace "{ keptRepository } } }" "{ omittedRepository } } }") == ["K9"]
#guard ids (keptFold.replace "{ membership } else" "{ omittedRepository } else") == ["K9"]
-- The fold must start from the guarded parameter.
#guard ids ((keptFold.replace "membership = start" "membership = again(start)") ++
  " fn again(m: MonthMembership): MonthMembership { return m }") == ["K9"]
#guard ids (keptFold.replace "when start == keptRepository" "when start == omittedRepository") == ["K9"]
-- The guarantee and its guard name the same tag.
#guard ids (keptFold.replace "result == keptRepository when" "result == omittedRepository when") == ["K9"]

-- A match keeps the tag when each arm does, and an `if` may sit inside an arm.
def keptMatch := keptFold.replace
  "if day.count <= 0 { membership } else { keptRepository }"
  "match membership { keptRepository => keptRepository omittedRepository => if day.count <= 0 { membership } else { keptRepository } }"

#guard ids keptMatch == []
#guard ids (keptMatch.replace "keptRepository => keptRepository" "keptRepository => omittedRepository") == ["K9"]

-- The conformance example is checked as a whole program too.
private def keptFoldExample : String := include_str "../../targets/conformance/examples/kept_fold.bm"

#guard (checkCommand "kept_fold.bm" keptFoldExample).exit == 0
#guard (checkCommand "kept_fold.bm" (keptFoldExample.replace "      keptRepository\n" "      omittedRepository\n")).exit != 0

end ButtermilkTest.Verification
