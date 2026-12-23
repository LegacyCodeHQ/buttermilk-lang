import ButtermilkTest.Verification
import ButtermilkText.Command

/-! A guarantee for every item of a list (notebook: reference/verification#a-guarantee-for-every-item). -/

namespace ButtermilkTest.Verification

open ButtermilkText

/-- A program that uses all it declares, so the verifier runs on it. `f` returns a `result`,
promises `promise` and has the body `body`. -/
private def every (promise body : String) (result : String := "Day") (read : String := "end") : String :=
  "type Day: int op Day: < type Row: (own: Day, day: Day) type Rows: list<Row> type Span: (first: Day, last: Day) " ++
  "type Plan: (rows: Rows, others: Rows) " ++
  "fn later(a: Day, b: Day): Day ensures result >= a ensures result >= b { return if a < b { b } else { a } } " ++
  "fn f(plan: Plan, rows: Rows, day: Day): " ++ result ++ " ensures " ++ promise ++ " { " ++ body ++ " } " ++
  "entry fn run(plan: Plan, rows: Rows, day: Day, span: Span): Day { let end: " ++ result ++ " = f(plan, rows, day) " ++
  "let a: Day = for row in plan.rows with x = later(span.first, span.last) { later(x, row.own) } " ++
  "return for row in plan.others with x = later(a, " ++ read ++ ") { later(x, row.day) } }"

private def uses := "let u: Day = for row in plan.rows with x = day { later(x, row.own) } "
private def most := "result >= row.day for row in rows"
private def fold (turn : String) := uses ++ "return for r in rows with x = u { " ++ turn ++ " }"

-- A fold that takes the later day, with a helper or written out.
#guard ids (every most (fold "later(x, r.day)")) == []
#guard ids (every most (fold "later(r.day, x)")) == []
#guard ids (every most (fold "if x < r.day { r.day } else { x }")) == []
#guard ids (every most (fold "let y: Day = later(r.day, r.own) later(y, x)")) == []
#guard ids (every "result >= row.day for row in plan.others" (uses ++
  "let v: Day = for r in rows with x = u { later(x, r.day) } return for r in plan.others with x = v { later(x, r.day) }")) == []

-- What is done with the fold's result afterwards: a local, a helper, another fold, both branches.
#guard ids (every most (uses ++ "let v: Day = for r in rows with x = u { later(x, r.day) } return v")) == []
#guard ids (every most (uses ++ "let v: Day = for r in rows with x = day { later(x, r.day) } return later(u, v)")) == []
#guard ids (every most (uses ++ "let v: Day = for r in rows with x = u { later(x, r.day) } return for r in plan.others with y = v { later(y, r.day) }")) == []
#guard ids (every most (uses ++ "let v: Day = for r in rows with x = day { later(x, r.day) } return if v < u { u } else { v }")) == []

-- A part of the result, and the earliest day.
#guard ids (every "result.last >= row.day for row in rows" (uses ++
  "let v: Day = for r in rows with x = day { later(x, r.day) } return (first = u, last = v)") "Span" "later(end.first, end.last)") == []
#guard ids (every "result.last >= row.day for row in rows"
  (uses ++ "return for r in rows with s = (first = u, last = day) { (first = r.own, last = later(s.last, r.day)) }")
  "Span" "later(end.first, end.last)") == []
#guard ids (every "result <= row.day for row in rows" (fold "if r.day < x { r.day } else { x }")) == []

-- A turn that misses its own item, one that loses earlier ones, and a list never gone over.
#guard ids (every most (fold "if r.day < x { later(x, r.day) } else { x }")) == ["K5"]
#guard ids (every most (fold "if x < r.day { x } else { later(x, r.own) }")) == ["K5"]
#guard ids (every most (fold "later(r.day, r.own)")) == ["K5"]
#guard ids (every most (fold "later(x, r.own)")) == ["K5"]
#guard ids (every most (uses ++ "let v: Day = for r in rows with x = u { later(x, r.day) } return if u < day { v } else { u }")) == ["K5"]
#guard ids (every "result >= row.day for row in plan.others" (fold "later(x, r.day)")) == ["K5"]
#guard ids (every "result > row.day for row in rows" (fold "later(x, r.day)")) == ["K5"]
#guard ids (every "result <= row.day for row in rows" (fold "later(x, r.day)")) == ["K5"]
#guard ids (every "result.first >= row.day for row in rows" (uses ++
  "let v: Day = for r in rows with x = day { later(x, r.day) } return (first = u, last = v)") "Span" "later(end.first, end.last)") == ["K5"]

-- The names: a list a parameter holds, a new name for the item, and names there are.
#guard ids (every "result >= row.day for row in day" (fold "later(x, r.day)")) == ["K2"]
#guard ids (every "result >= row.day for row in others" (fold "later(x, r.day)")) == ["K2"]
#guard ids (every "result >= day.day for day in rows" (fold "later(x, r.day)")) == ["K2"]
#guard ids (every "result >= result.day for result in rows" (fold "later(x, r.day)")) == ["K2"]
#guard ids (every "result >= other.day for row in rows" (fold "later(x, r.day)")) == ["K2"]
#guard ids (every "result >= row.none for row in rows" (fold "later(x, r.day)")) != []

-- A list written out is no name, and a condition does not go with `for` yet.
#guard ids (every "result >= row.day for row in [day]" (fold "later(x, r.day)")) == ["P36"]
#guard ids (every "result >= row.day for row of rows" (fold "later(x, r.day)")) == ["P36"]
#guard ids (every "result >= row.day for row in rows when day == 1" (fold "later(x, r.day)")) == ["P19"]

-- A guarantee for every item says nothing to a caller yet, and is not taken for one about the item's name.
#guard ids (("type Day: int op Day: < type Row: (day: Day) type Rows: list<Row> " ++
  "fn later(a: Day, b: Day): Day ensures result >= a ensures result >= b { return if a < b { b } else { a } } " ++
  "fn f(rows: Rows, day: Day): Day ensures result >= row.day for row in rows { return for r in rows with x = day { later(x, r.day) } } " ++
  "fn g(rows: Rows, row: Row, day: Day): Day ensures result >= row.day { return if day < row.day { f(rows, day) } else { day } } " ++
  "entry fn run(rows: Rows, row: Row, day: Day): Day { return g(rows, row, day) }")) == ["K5"]

-- The conformance example is checked as a whole program too.
private def everyItem : String := include_str "../../targets/conformance/examples/every_item.bm"

#guard (checkCommand "every_item.bm" everyItem).exit == 0
#guard (checkCommand "every_item.bm" (everyItem.replace "if row.heading < earliest" "if earliest < row.heading")).exit != 0

end ButtermilkTest.Verification
