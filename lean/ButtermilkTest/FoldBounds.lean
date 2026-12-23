import ButtermilkTest.Verification
import ButtermilkText.Command

/-! A comparison a fold keeps (notebook: reference/verification#a-comparison-a-fold-keeps). -/

namespace ButtermilkTest.Verification

open ButtermilkText

/-- A program that uses all it declares, so the verifier runs on it. `est` promises
`promise`, starts its fold from `start` and gives `turn` each turn. -/
private def fold (promise start turn : String) : String :=
  "type Day: int op Day: < type Row: (heading: Day) type Rows: list<Row> " ++
  "fn later(a: Day, b: Day): Day ensures result >= a { return if a < b { b } else { a } } " ++
  "fn est(rows: Rows, day: Day): Day ensures " ++ promise ++ " " ++
  "{ return for row in rows with latest = " ++ start ++ " { " ++ turn ++ " } } " ++
  "entry fn run(rows: Rows, day: Day): Day " ++
  "{ return for row in rows with last = est(rows, day) { later(last, row.heading) } }"

private def keeps := "later(latest, row.heading)"

-- The start has the comparison, and each turn keeps it.
#guard ids (fold "result >= day" "day" keeps) == []
#guard ids (fold "result >= day" "later(day, 3)" keeps) == []
#guard ids (fold "result >= day" "day" "if latest < row.heading { row.heading } else { latest }") == []
#guard ids (fold "result <= day" "day" "if row.heading < latest { row.heading } else { latest }") == []
#guard ids (fold "result == day" "day" "latest") == []
#guard ids (fold "result >= day - 1" "day" keeps) == []
-- Through a local value, and through a fold inside the fold.
#guard ids (fold "result >= day" "day" "let next: Day = row.heading later(latest, next)") == []
#guard ids (fold "result >= day" "day" "for other in rows with inner = latest { later(inner, other.heading) }") == []

-- A start without it, even when every turn would keep it: there may be no items.
#guard ids (fold "result >= day" "later(3, day)" keeps) == ["K5"]
#guard ids (fold "result > day" "day" keeps) == ["K5"]
-- A turn that can lose it.
#guard ids (fold "result >= day" "day" "row.heading") == ["K5"]
#guard ids (fold "result >= day" "day" "later(row.heading, latest)") == ["K5"]
#guard ids (fold "result >= day" "day" "if latest < row.heading { latest } else { row.heading }") == ["K5"]
#guard ids (fold "result <= day" "day" keeps) == ["K5"]
-- An `int` sum can be less than what was added to.
#guard ids ((fold "result >= day" "day" "latest + row.heading").replace "op Day: <" "op Day: <, +") == ["K5"]
-- The fold's own value can take no name the guarantee reads: names do not repeat.
#guard ids ((fold "result >= day" "day" "later(day, row.heading)").replace "with latest = day" "with day = day") == ["M11"]

-- The conformance example is checked as a whole program too.
private def foldBounds : String := include_str "../../targets/conformance/examples/fold_bounds.bm"

#guard (checkCommand "fold_bounds.bm" foldBounds).exit == 0
#guard (checkCommand "fold_bounds.bm" (foldBounds.replace "done => latest" "done => milestone.day")).exit != 0

end ButtermilkTest.Verification
