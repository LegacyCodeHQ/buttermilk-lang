import ButtermilkTest.Verification
import ButtermilkText.Command

/-! A call in a condition (notebook: reference/verification#a-call-in-a-condition). -/

namespace ButtermilkTest.Verification

open ButtermilkText

/-- A program that uses all it declares. `f` takes `params`, promises `promise` and has the body `body`. -/
private def asked (promise body : String) (params := "m: M, rows: Rows, own: Day") (passed := "m, rows, own") : String :=
  "type Day: int op Day: < type Id: string op Id: == type Waits: yes | no op Waits: == type Ids: list<Id> " ++
  "type M: (on: Ids, state: Waits, limit: Day) type Row: (id: Id, day: Day, other: Id) type Rows: list<Row> " ++
  "fn later(a: Day, b: Day): Day ensures result >= a ensures result >= b { return if a < b { b } else { a } } " ++
  "fn waits(m: M, id: Id): Waits { return for o in m.on with w = no { if o == id { yes } else { w } } } " ++
  "fn also(m: M, id: Id): Waits { return for o in m.on with w = yes { if o == id { no } else { w } } } " ++
  "fn size(row: Row, day: Day): Day { return if day < row.day { row.day } else { day } } " ++
  "fn known(m: M, rows: Rows, own: Day): Day ensures result >= row.day for row in rows when waits(m, row.id) == yes " ++
  "{ return for row in rows with d = own { if waits(m, row.id) == yes { later(d, row.day) } else { d } } } " ++
  "fn f(" ++ params ++ "): Day ensures " ++ promise ++ " { " ++ body ++ " } " ++
  "fn rest(m: M, rows: Rows, own: Day): Day { return for row in rows with d = later(own, m.limit) " ++
  "{ if also(m, row.other) == yes { size(row, d) } else { d } } } " ++
  "entry fn run(m: M, rows: Rows, own: Day): Day { return if m.state == yes { f(" ++ passed ++ ") } " ++
  "else { later(known(m, rows, own), rest(m, rows, own)) } }"

private def rowsWhen (condition : String) := "result >= row.day for row in rows when " ++ condition
private def waiting := "waits(m, row.id) == yes"
private def turns (test : String) (yes := "later(d, row.day)") (no := "d") (first := "") :=
  "return for row in rows with d = own { " ++ first ++ "if " ++ test ++ " { " ++ yes ++ " } else { " ++ no ++ " } }"

-- A turn that makes the same call may skip where it came out otherwise.
#guard ids (asked (rowsWhen waiting) (turns waiting)) == []
#guard ids (asked (rowsWhen "waits(m, row.id) != no") (turns "waits(m, row.id) == no" "d" "later(d, row.day)")) == []
#guard ids (asked (rowsWhen "size(row, m.limit) < own") (turns "size(row, m.limit) < own")) == []

-- Through a local, for the call or an argument of it, and in a `match`.
#guard ids (asked (rowsWhen waiting) (turns "w == yes" (first := "let w: Waits = waits(m, row.id) "))) == []
#guard ids (asked (rowsWhen waiting) (turns "waits(m, i) == yes" (first := "let i: Id = row.id "))) == []
#guard ids (asked (rowsWhen waiting)
  "return for row in rows with d = own { let w: Waits = waits(m, row.id) match w { yes => later(d, row.day) no => d } }") == []

-- Joined with other comparisons.
#guard ids (asked (rowsWhen (waiting ++ " and row.day < m.limit")) (turns (waiting ++ " and row.day < m.limit"))) == []
#guard ids (asked (rowsWhen (waiting ++ " or row.day < m.limit")) (turns (waiting ++ " or row.day < m.limit"))) == []
#guard ids (asked (rowsWhen (waiting ++ " and row.day < m.limit"))
  (turns waiting "if row.day < m.limit { later(d, row.day) } else { d }")) == []

-- Passed on by a caller, and about no list.
#guard ids (asked (rowsWhen waiting) "return known(m, rows, own)") == []
#guard ids (asked (rowsWhen (waiting ++ " and row.day < m.limit")) "return known(m, rows, own)") == []
private def single (body : String) := asked "result >= m.limit when waits(m, id) == yes" body "m: M, id: Id, own: Day" "m, \"a\", own"
#guard ids (single "return if waits(m, id) == yes { later(own, m.limit) } else { own }") == []

-- Refused: another argument, another function, another answer, or too little.
#guard ids (asked (rowsWhen waiting) (turns "waits(m, row.other) == yes")) == ["K5"]
#guard ids (asked (rowsWhen waiting) (turns "also(m, row.id) == yes")) == ["K5"]
#guard ids (asked (rowsWhen waiting) (turns "waits(m, row.id) == no")) == ["K5"]
#guard ids (asked (rowsWhen waiting) (turns waiting "d" "later(d, row.day)")) == ["K5"]
#guard ids (asked (rowsWhen waiting) (turns (waiting ++ " and row.day < m.limit"))) == ["K5"]
#guard ids (asked (rowsWhen (waiting ++ " or row.day < m.limit")) "return known(m, rows, own)") == ["K5"]
#guard ids (asked (rowsWhen "size(row, own) < m.limit") (turns "size(row, m.limit) < m.limit")) == ["K5"]
#guard ids (single "return if waits(m, id) == yes { own } else { later(own, m.limit) }") == ["K5"]
#guard ids (asked (rowsWhen "nope(m, row.id) == yes") (turns waiting)) == ["K2"]

private def milestones : String := include_str "../../targets/conformance/examples/waiting_milestones.bm"

#guard (checkCommand "waiting_milestones.bm" milestones).exit == 0
#guard (checkCommand "waiting_milestones.bm"
  (milestones.replace "waitsOn(milestone, row.milestone.id) == yes {" "waitsOn(row.milestone, milestone.id) == yes {")).exit != 0

end ButtermilkTest.Verification
