import ButtermilkTest.Verification
import ButtermilkText.Command

/-! A guarantee for every item of a list, or for some (notebook:
reference/verification#a-guarantee-for-every-item). -/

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

-- A list written out is no name.
#guard ids (every "result >= row.day for row in [day]" (fold "later(x, r.day)")) == ["P36"]
#guard ids (every "result >= row.day for row of rows" (fold "later(x, r.day)")) == ["P36"]

-- A guarantee for every item is not taken for one about something with the item's name.
#guard ids (("type Day: int op Day: < type Row: (day: Day) type Rows: list<Row> " ++
  "fn later(a: Day, b: Day): Day ensures result >= a ensures result >= b { return if a < b { b } else { a } } " ++
  "fn f(rows: Rows, day: Day): Day ensures result >= row.day for row in rows { return for r in rows with x = day { later(x, r.day) } } " ++
  "fn g(rows: Rows, row: Row, day: Day): Day ensures result >= row.day { return if day < row.day { f(rows, day) } else { day } } " ++
  "entry fn run(rows: Rows, row: Row, day: Day): Day { return g(rows, row, day) }")) == ["K5"]

/-- A program whose `f` promises `result >= row.day` for the rows that meet `condition`, and folds with `turn`. -/
private def listed (condition turn : String) (promise : String := "result >= row.day") : String :=
  "type Day: int op Day: < op Day: == type Id: string op Id: == type Status: open | done | late(by: Day) op Status: == " ++
  "type Launch: (id: Id, day: Day) type Row: (day: Day, own: Day, status: Status, launch: Launch) type Rows: list<Row> " ++
  "fn later(a: Day, b: Day): Day ensures result >= a ensures result >= b { return if a < b { b } else { a } } " ++
  "fn f(rows: Rows, launch: Launch, day: Day): Day ensures " ++ promise ++ " for row in rows when " ++ condition ++
  " { return for r in rows with x = later(launch.day, day) { " ++ turn ++ " } } " ++
  "fn used(rows: Rows, id: Id, day: Day): Day { return for r in rows with x = day { " ++
  "if r.status == done or r.launch.id == id or r.own == x { later(r.launch.day, x) } else { x } } } " ++
  "fn known(row: Row): Day { return match row.status { open => row.day done => row.own late => row.status.by } } " ++
  "entry fn run(rows: Rows, launch: Launch, row: Row, day: Day): Day { " ++
  "return later(f(rows, launch, day), later(used(rows, launch.id, day), known(row))) }"

private def takes := "later(x, r.day)"
private def skipUnless (test : String) := "if " ++ test ++ " { " ++ takes ++ " } else { x }"
private def skipIf (test : String) := "if " ++ test ++ " { x } else { " ++ takes ++ " }"

-- One comparison, tested by `if` or by `match`, and a fold that skips nothing.
#guard ids (listed "row.status == open" takes) == []
#guard ids (listed "row.status == open" (skipUnless "r.status == open")) == []
#guard ids (listed "row.status == open" (skipUnless "open == r.status")) == []
#guard ids (listed "row.status == open" (skipIf "r.status == done")) == []
#guard ids (listed "row.status != done" (skipIf "r.status == done")) == []
#guard ids (listed "row.status == open" ("match r.status { open => " ++ takes ++ " done => x late => x }")) == []
#guard ids (listed "row.status == open" ("let s: Status = r.status " ++ skipUnless "s == open")) == []
#guard ids (listed "row.launch.id == launch.id" (skipUnless "launch.id == r.launch.id")) == []
#guard ids (listed "row.launch.id == \"a\"" (skipUnless "r.launch.id == \"a\"")) == []
#guard ids (listed "row.own < day" (skipUnless "r.own < day")) == []
#guard ids (listed "row.own < day" (skipIf "day < r.own")) == []
#guard ids (listed "row.own == 5" (skipIf "r.own < 5")) == []

-- Wrong skips.
#guard ids (listed "row.status == open" (skipIf "r.status == open")) == ["K5"]
#guard ids (listed "row.status == open" (skipUnless "r.status == done")) == ["K5"]
#guard ids (listed "row.status != done" (skipUnless "r.status == open")) == ["K5"]
#guard ids (listed "row.status == open" ("match r.status { open => x done => " ++ takes ++ " late => x }")) == ["K5"]
#guard ids (listed "row.launch.id == launch.id" (skipIf "launch.id == r.launch.id")) == ["K5"]
#guard ids (listed "row.launch.id == \"a\"" (skipUnless "r.launch.id == \"b\"")) == ["K5"]
#guard ids (listed "row.own < day" (skipUnless "r.own < x")) == ["K5"]
#guard ids (listed "row.own < day" (skipUnless "r.day < day")) == ["K5"]
#guard ids (listed "row.own == 5" (skipIf "r.own < 6")) == ["K5"]

-- A turn that skips the right items still keeps what earlier ones gained.
#guard ids (listed "row.status == open" "if r.status == open { later(x, r.day) } else { r.own }") == ["K5"]
#guard ids (listed "row.status == open" "if r.status == open { r.day } else { x }") == ["K5"]

-- Joined conditions.
private def openAndOurs := "row.status == open and row.launch.id == launch.id"
private def openOrOurs := "row.status == open or row.launch.id == launch.id"
#guard ids (listed openAndOurs (skipUnless "r.status == open and r.launch.id == launch.id")) == []
#guard ids (listed openAndOurs (skipUnless "r.launch.id == launch.id and r.status == open")) == []
#guard ids (listed openAndOurs (skipUnless "r.status == open")) == []
#guard ids (listed openAndOurs ("if r.status == open { " ++ skipUnless "r.launch.id == launch.id" ++ " } else { x }")) == []
#guard ids (listed openAndOurs (skipUnless "r.status == open or r.launch.id == launch.id")) == []
#guard ids (listed openAndOurs (skipUnless "r.status == open and r.own < day")) == ["K5"]
#guard ids (listed openAndOurs (skipIf "r.status == open or r.launch.id == launch.id")) == ["K5"]
#guard ids (listed openOrOurs (skipUnless "r.status == open or r.launch.id == launch.id")) == []
#guard ids (listed openOrOurs ("if r.status == open { " ++ takes ++ " } else { " ++ skipUnless "r.launch.id == launch.id" ++ " }")) == []
#guard ids (listed openOrOurs (skipUnless "r.status == open and r.launch.id == launch.id")) == ["K5"]
#guard ids (listed openOrOurs (skipUnless "r.status == open")) == ["K5"]

-- `and` binds tighter than `or`.
private def joined := "row.status == open and row.launch.id == launch.id or row.own < day"
#guard ids (listed joined (skipUnless "r.status == open and r.launch.id == launch.id or r.own < day")) == []
#guard ids (listed joined (skipUnless "r.status == open and (r.launch.id == launch.id or r.own < day)")) == ["K5"]

-- What a condition may read: the item and the parameters, whose types compare.
#guard ids (listed "result == day" takes) != []
#guard ids (listed "other.status == open" takes) == ["K2"]
#guard ids (listed "row.status == shut" takes) == ["K2"]
#guard ids (listed "row.status == day" takes) == ["K2"]
#guard ids (listed "" takes) != []

/-- A program whose `g` promises `promise` and has the body `body`, over an `f` that promises `inner`. -/
private def caller (promise body inner : String) : String :=
  "type Day: int op Day: < type Id: string op Id: == type Status: open | done op Status: == " ++
  "type Row: (day: Day, status: Status, id: Id) type Rows: list<Row> type Plan: (rows: Rows, others: Rows, id: Id, day: Day) " ++
  "fn later(a: Day, b: Day): Day ensures result >= a ensures result >= b { return if a < b { b } else { a } } " ++
  "fn sooner(a: Day, b: Day): Day ensures result <= a ensures result <= b { return if a < b { a } else { b } } " ++
  "fn f(rows: Rows, first: Id, id: Id, day: Day): Day ensures " ++ inner ++
  " { let start: Day = if first == id { day } else { later(day, day) } return for r in rows with x = start { later(x, r.day) } } " ++
  "fn g(plan: Plan, id: Id, day: Day): Day ensures " ++ promise ++ " { " ++ body ++ " } " ++
  "entry fn run(plan: Plan, row: Row, day: Day): Day { let a: Day = sooner(g(plan, row.id, day), f(plan.others, \"a\", plan.id, plan.day)) " ++
  "return if row.status == open { a } else { row.day } }"

private def whole := "result >= row.day for row in rows"
private def ofId := "result >= row.day for row in rows when row.id == id"
private def owedId := "result >= row.day for row in plan.rows when row.id == id"

-- What a called function guarantees, returned as it is, saved, inside another call, and in a branch.
#guard ids (caller "result >= row.day for row in plan.rows" "return f(plan.rows, id, id, day)" whole) == []
#guard ids (caller "result >= r.day for r in plan.rows" "let x: Day = f(plan.rows, id, id, day) return x" whole) == []
#guard ids (caller "result >= row.day for row in plan.rows" "return later(day, f(plan.rows, id, id, day))" whole) == []
#guard ids (caller "result >= row.day for row in plan.rows" "return later(later(f(plan.rows, id, id, day), day), plan.day)" whole) == []
#guard ids (caller "result >= row.day for row in plan.rows"
  "let x: Day = f(plan.rows, id, id, day) return if day < plan.day { later(x, day) } else { x }" whole) == []
#guard ids (caller "result >= row.day for row in plan.rows"
  "return for r in plan.others with x = f(plan.rows, id, id, day) { later(x, r.day) }" whole) == []

-- Another list, a result that may be earlier, and a guarantee the function called does not make.
#guard ids (caller "result >= row.day for row in plan.others" "return f(plan.rows, id, id, day)" whole) == ["K5"]
#guard ids (caller "result >= row.day for row in plan.rows" "return sooner(day, f(plan.rows, id, id, day))" whole) == ["K5"]
#guard ids (caller "result >= row.day for row in plan.rows" "return if day < plan.day { f(plan.rows, id, id, day) } else { day }" whole) == ["K5"]
#guard ids (caller "result > row.day for row in plan.rows" "return f(plan.rows, id, id, day)" whole) == ["K5"]
#guard ids (caller "result <= row.day for row in plan.rows" "return f(plan.rows, id, id, day)" whole) == ["K5"]
#guard ids (caller "result >= row.day for row in plan.rows" "return f(plan.rows, id, id, day)" "result >= day") == ["K5"]

-- The condition of the function called, with the arguments in place of its parameters.
#guard ids (caller owedId "return f(plan.rows, id, id, day)" ofId) == []
#guard ids (caller owedId "return f(plan.rows, id, id, day)" whole) == []
#guard ids (caller "result >= row.day for row in plan.rows when plan.id == row.id" "return f(plan.rows, id, plan.id, day)" ofId) == []
#guard ids (caller "result >= row.day for row in plan.rows when row.id == \"a\"" "return f(plan.rows, id, \"a\", day)" ofId) == []
#guard ids (caller "result >= row.day for row in plan.rows when row.id == id and row.status == open" "return f(plan.rows, id, id, day)" ofId) == []
#guard ids (caller "result >= row.day for row in plan.rows when row.id == id or row.id == plan.id" "return f(plan.rows, id, plan.id, day)"
  "result >= row.day for row in rows when row.id == id or row.id == first") == []
#guard ids (caller owedId "return f(plan.rows, id, plan.id, day)" ofId) == ["K5"]
#guard ids (caller "result >= row.day for row in plan.rows when row.id == \"a\"" "return f(plan.rows, id, \"b\", day)" ofId) == ["K5"]
#guard ids (caller "result >= row.day for row in plan.rows" "return f(plan.rows, id, id, day)" ofId) == ["K5"]
#guard ids (caller "result >= row.day for row in plan.rows when row.id == id or row.id == plan.id" "return f(plan.rows, id, id, day)" ofId) == ["K5"]
#guard ids (caller owedId "return f(plan.rows, plan.id, id, day)" "result >= row.day for row in rows when row.id == id and row.id == first") == ["K5"]

-- A guarantee that is not proved gives its caller nothing.
#guard ids (caller "result <= row.day for row in plan.rows" "return f(plan.rows, id, id, day)" "result <= row.day for row in rows") == ["K5", "K5"]

/-- A program whose rows are for a launch and a stage, or for none; `f` promises `result >= row.day`
for the rows that meet `condition`, and folds with a turn that is `taken` for a row with them and `missing` for one without. -/
private def chosen (condition taken : String) (missing : String := "x") : String :=
  "type Day: int op Day: < type Id: string op Id: == type Stage: early | late op Stage: == " ++
  "type Target: none | some(id: Id, stage: Stage, size: Day) type Row: (day: Day, target: Target) type Rows: list<Row> " ++
  "fn later(a: Day, b: Day): Day ensures result >= a ensures result >= b { return if a < b { b } else { a } } " ++
  "fn f(rows: Rows, id: Id, size: Day): Day ensures result >= row.day for row in rows when " ++ condition ++
  " { let start: Day = if id == \"z\" { size } else { later(size, size) } return for r in rows with x = start { match r.target { none => " ++ missing ++ " some => " ++ taken ++ " } } } " ++
  "fn used(row: Row, id: Id): Day { return match row.target { none => row.day " ++
  "some => if row.target.id == id and row.target.stage == early { row.target.size } else { row.day } } } " ++
  "entry fn run(rows: Rows, row: Row, id: Id, size: Day): Day { return later(f(rows, id, size), used(row, id)) }"

private def all3 := "row.target == some(id = id, stage = early, size = size)"
private def yes := "later(x, r.day)"

-- A choice with its parts, written on either side: the tag, and each part.
#guard ids (chosen all3 yes) == []
#guard ids (chosen all3 ("if r.target.id == id and r.target.stage == early { " ++ yes ++ " } else { x }")) == []
#guard ids (chosen "some(id = id, stage = early, size = size) == row.target" ("if r.target.id == id { " ++ yes ++ " } else { x }")) == []
#guard ids (chosen all3 ("if r.target.stage == late { x } else { " ++ yes ++ " }")) == []
#guard ids (chosen "row.target == some(id = \"a\", stage = early, size = 5)" ("if r.target.size < 5 { x } else { " ++ yes ++ " }")) == []
#guard ids (chosen "row.target == none" "x" yes) == []

-- Skipping a row the promise is about.
#guard ids (chosen all3 "x") == ["K5"]
#guard ids (chosen all3 ("if r.target.id == id { x } else { " ++ yes ++ " }")) == ["K5"]
#guard ids (chosen all3 ("if r.target.stage == late { " ++ yes ++ " } else { x }")) == ["K5"]
#guard ids (chosen "row.target == some(id = \"a\", stage = early, size = 5)" ("if r.target.size < 6 { x } else { " ++ yes ++ " }")) == ["K5"]
#guard ids (chosen "row.target == none" yes) == ["K5"]

-- `!=` leaves out only the row that has them all.
#guard ids (chosen "row.target != some(id = id, stage = early, size = size)" yes yes) == []
#guard ids (chosen "row.target != some(id = id, stage = early, size = size)" yes) == ["K5"]
#guard ids (chosen "row.target != some(id = id, stage = early, size = size)" ("if r.target.id == id { x } else { " ++ yes ++ " }") yes) == ["K5"]

-- Parts there are, in order.
#guard ids (chosen "row.target == some(id = id, stage = early)" yes) == ["K2"]
#guard ids (chosen "row.target == some(stage = early, id = id, size = size)" yes) == ["K2"]
#guard ids (chosen "row.target == other(id = id)" yes) == ["K2"]

/-- A program whose `f` promises `result` compares with `written` for each launch, and folds with `turn`. -/
private def calls (written turn : String) (comparison : String := ">=") (condition : String := "") : String :=
  "type Day: int op Day: < type Row: (day: Day) type Rows: list<Row> type Launch: (day: Day, own: Day) type Launches: list<Launch> " ++
  "fn later(a: Day, b: Day): Day ensures result >= a ensures result >= b { return if a < b { b } else { a } } " ++
  "fn sooner(a: Day, b: Day): Day ensures result <= a ensures result <= b { return if a < b { a } else { b } } " ++
  "fn last(rows: Rows, launch: Launch, day: Day): Day { return for row in rows with x = later(launch.day, day) { later(x, row.day) } } " ++
  "fn after(day: Day, limit: Day): Day { return if day < limit { limit } else { day } } " ++
  "fn f(rows: Rows, launches: Launches, launch: Launch, day: Day): Day ensures result " ++ comparison ++ " " ++ written ++
  " for k in launches" ++ condition ++ " { let start: Day = sooner(launch.day, last(rows, launch, day)) " ++
  "return for l in launches with x = start { " ++ turn ++ " } } " ++
  "entry fn run(rows: Rows, launches: Launches, launch: Launch, day: Day): Day " ++
  "{ return sooner(f(rows, launches, launch, day), after(launch.own, 3)) }"

private def lastOf := "last(rows, k, day)"

-- The same call for the turn's own item: as an argument, saved, nested, and from a part of the item.
#guard ids (calls lastOf "later(x, last(rows, l, day))") == []
#guard ids (calls lastOf "let own: Day = last(rows, l, day) later(own, x)") == []
#guard ids (calls lastOf "let one: Launch = l later(x, last(rows, one, day))") == []
#guard ids (calls lastOf "later(x, later(last(rows, l, day), l.own))") == []
#guard ids (calls "after(k.own, 5)" "later(x, after(l.own, 5))") == []
#guard ids (calls "after(k.own, launch.day)" "let own: Day = l.own later(after(own, launch.day), x)") == []
#guard ids (calls lastOf "sooner(x, last(rows, l, day))" "<=") == []
#guard ids (calls lastOf "if l.day < launch.day { later(x, last(rows, l, day)) } else { x }" ">=" " when k.day < launch.day") == []

-- Another call, another argument, a turn that skips the item, and a comparison the wrong way.
#guard ids (calls lastOf "later(x, after(l.own, 5))") == ["K5"]
#guard ids (calls lastOf "later(x, last(rows, launch, day))") == ["K5"]
#guard ids (calls lastOf "later(x, last(rows, l, x))") == ["K5"]
#guard ids (calls lastOf "sooner(x, last(rows, l, day))") == ["K5"]
#guard ids (calls lastOf "last(rows, l, day)") == ["K5"]
#guard ids (calls lastOf "later(x, last(rows, l, day))" ">") == ["K5"]
#guard ids (calls "after(k.own, 5)" "later(x, after(l.own, 6))") == ["K5"]
#guard ids (calls "after(k.own, 5)" "later(x, after(l.day, 5))") == ["K5"]
#guard ids (calls lastOf "let own: Day = last(rows, launch, day) later(own, x)") == ["K5"]
#guard ids (calls lastOf "if l.day < launch.day { later(x, last(rows, l, day)) } else { x }") == ["K5"]
#guard ids (calls "last(rows, other, day)" "later(x, last(rows, l, day))") == ["K2"]

-- The conformance examples are checked as whole programs too.
private def everyItem : String := include_str "../../targets/conformance/examples/every_item.bm"

#guard (checkCommand "every_item.bm" everyItem).exit == 0
#guard (checkCommand "every_item.bm" (everyItem.replace "if row.heading < earliest" "if earliest < row.heading")).exit != 0

private def someItems : String := include_str "../../targets/conformance/examples/some_items.bm"

#guard (checkCommand "some_items.bm" someItems).exit == 0
#guard (checkCommand "some_items.bm" (someItems.replace "row.status == open and row.launch == launch.id {" "row.status == open or row.launch == launch.id {")).exit == 0
#guard (checkCommand "some_items.bm" (someItems.replace "row.status == open and row.launch == launch.id {" "row.status == done and row.launch == launch.id {")).exit != 0

end ButtermilkTest.Verification
