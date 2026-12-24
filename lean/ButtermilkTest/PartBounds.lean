import ButtermilkTest.Verification
import ButtermilkText.Command

/-! A comparison of a part of the result (notebook: reference/verification#comparing-a-part-of-the-result). -/

namespace ButtermilkTest.Verification

open ButtermilkText

/-- A program that uses all it declares, so the verifier runs on it. `row` promises
`promise` and has the body `body`. -/
private def part (promise body : String) : String :=
  "type Day: int op Day: < type Span: (first: Day, last: Day) type Row: (own: Day, span: Span) type Days: list<Day> " ++
  "fn later(a: Day, b: Day): Day ensures result >= a { return if a < b { b } else { a } } " ++
  "fn row(days: Days, due: Span, today: Day): Row ensures " ++ promise ++ " { " ++ body ++ " } " ++
  "entry fn run(days: Days, due: Span, today: Day): Day { let r: Row = row(days, due, today) " ++
  "return for day in days with end = later(due.first, due.last) " ++
  "{ later(end, later(r.own, later(r.span.first, later(day, r.span.last)))) } }"

private def used := "let used: Day = for day in days with end = today { later(end, day) } "
private def spanned (last : String) := used ++ "return (own = used, span = (first = today, last = " ++ last ++ "))"

-- The value written for the part has the comparison.
#guard ids (part "result.own >= due.first" (used ++ "return (own = later(due.first, used), span = due)")) == []
#guard ids (part "result.span.last >= due.last" (spanned "later(due.last, today)")) == []
#guard ids (part "result.span.last >= due.last" (spanned "if due.last < today { today } else { due.last }")) == []
#guard ids (part "result.span.last == due.last" (spanned "due.last")) == []
#guard ids (part "result.span.last >= due.last - 1" (spanned "due.last")) == []
-- A record that is copied whole, or with other parts changed.
#guard ids (part "result.span.last == due.last" (used ++ "return (own = used, span = due)")) == []
#guard ids (part "result.span.last == due.last" (used ++ "return (own = used, span = (due with first = today))")) == []

-- Through locals, and through both branches of a conditional.
#guard ids (part "result.span.last >= due.last" (used ++
  "let span: Span = (first = today, last = later(due.last, today)) return (own = used, span = span)")) == []
#guard ids (part "result.span.last >= due.last" (used ++
  "let r: Row = (own = used, span = (first = today, last = later(due.last, today))) let s: Row = r return s")) == []
#guard ids (part "result.span.last >= due.last" (used ++
  "return if used < today { (own = used, span = due) } else { (own = today, span = (first = used, last = later(due.last, used))) }")) == []

-- Through a loop that gives a record each turn.
private def looped (start turn : String) :=
  "return for day in days with r = (own = today, span = " ++ start ++ ") { " ++ turn ++ " }"
#guard ids (part "result.span.last >= due.last" (looped "due" "(own = day, span = (first = day, last = later(due.last, day)))")) == []
#guard ids (part "result.span.last >= due.last" (looped "due" "if r.own < day { r } else { (own = day, span = due) }")) == []
-- A turn can read the part it was given, and so knows the comparison of it.
#guard ids (part "result.span.last >= due.last" (looped "due" "(own = day, span = (r.span with last = later(r.span.last, day)))")) == []
#guard ids (part "result.span.last >= due.last" (looped "due" "if r.span.last < day { (own = day, span = (first = day, last = day)) } else { r }")) == []
#guard ids (part "result.span.last >= due.last" (looped "due" "(own = day, span = (r.span with last = later(day, r.span.last)))")) == ["K5"]
#guard ids (part "result.span.last >= due.last" (looped "due" "(own = day, span = (r.span with last = r.span.first))")) == ["K5"]
#guard ids (part "result.span.last >= due.last" (looped "due" "(own = day, span = (first = day, last = day))")) == ["K5"]
#guard ids (part "result.span.last >= due.last" (looped "(first = due.last, last = today)" "if r.own < day { r } else { (own = day, span = due) }")) == ["K5"]

-- Another part that has it, a branch that lacks it, a value that need not have it, and a strict comparison.
#guard ids (part "result.span.first >= due.last" (spanned "later(due.last, today)")) == ["K5"]
#guard ids (part "result.span.last >= due.last" (spanned "if due.last < today { due.last } else { today }")) == ["K5"]
#guard ids (part "result.span.last >= due.last" (spanned "later(today, due.last)")) == ["K5"]
#guard ids (part "result.span.last > due.last" (spanned "later(due.last, today)")) == ["K5"]
#guard ids (part "result.span.last >= due.last" (used ++
  "let span: Span = (first = later(due.last, today), last = today) return (own = used, span = span)")) == ["K5"]

/-- A program where `end` calls `spanOf`, which promises `promise` of its result. -/
private def caller (promise ensured body : String) : String :=
  "type Day: int op Day: < type Span: (first: Day, last: Day) type Row: (own: Day, span: Span) type Days: list<Day> " ++
  "fn later(a: Day, b: Day): Day ensures result >= a { return if a < b { b } else { a } } " ++
  "fn spanOf(start: Day, due: Day): Span ensures " ++ promise ++ " { return (first = start, last = later(due, start)) } " ++
  "fn lastOf(span: Span): Day ensures result >= span.last { return later(span.last, span.first) } " ++
  "fn rowOf(start: Day, due: Span): Row ensures result.span.last >= due.last { return (own = start, span = spanOf(start, due.last)) } " ++
  "fn end(days: Days, start: Day, due: Span): Day ensures " ++ ensured ++ " { " ++ body ++ " } " ++
  "entry fn run(days: Days, start: Day, due: Span): Day { let r: Row = rowOf(start, due) let n: Day = lastOf(r.span) " ++
  "let e: Day = end(days, start, due) return for day in days with acc = later(r.own, later(n, e)) { later(acc, day) } }"

private def dayEnd := "result >= due.last"
private def promised := "result.last >= due"
private def folded := "let all: Day = for day in days with acc = start { later(acc, day) } "

-- A caller reads the part that a helper promises.
#guard ids (caller promised dayEnd (folded ++ "let s: Span = spanOf(all, due.last) return s.last")) == []
#guard ids (caller promised dayEnd (folded ++ "let s: Span = spanOf(all, due.last) return later(s.last, s.first)")) == []
#guard ids (caller promised dayEnd (folded ++ "let r: Row = rowOf(all, due) return r.span.last")) == []
#guard ids (caller promised dayEnd (folded ++ "let r: Row = rowOf(all, due) let s: Span = r.span return s.last")) == []
#guard ids (caller promised dayEnd "return for day in days with acc = due.last { let from: Day = later(day, start) let s: Span = spanOf(from, acc) s.last }") == []
-- A helper's result passed straight to another helper.
#guard ids (caller promised dayEnd (folded ++ "return lastOf(spanOf(all, due.last))")) == []

-- What has no promise: another part, another argument, a promise the other way, a stricter comparison.
#guard ids (caller promised dayEnd (folded ++ "let s: Span = spanOf(all, due.last) return s.first")) == ["K5"]
#guard ids (caller promised dayEnd (folded ++ "let s: Span = spanOf(all, due.first) return s.last")) == ["K5"]
#guard ids (caller promised dayEnd (folded ++ "let r: Row = rowOf(all, due) return later(r.own, r.span.first)")) == ["K5"]
#guard ids (caller promised "result > due.last" (folded ++ "let s: Span = spanOf(all, due.last) return s.last")) == ["K5"]
#guard ids (caller promised dayEnd (folded ++ "return lastOf(spanOf(all, due.first))")) == ["K5"]
-- A promise the helper does not keep is refused, there and for the caller.
#guard (ids (caller "result.first >= due" dayEnd (folded ++ "let s: Span = spanOf(all, due.last) return s.first"))).contains "K5"

/-- A function that returns another's record keeps the promise about its part. -/
private def passed (ensured body : String) : String :=
  part ensured (used ++ body) |>.replace "fn row(" (
    "fn spanOf(start: Day, due: Day): Span ensures result.last >= due { return (first = start, last = later(due, start)) } " ++
    "fn rowOf(start: Day, due: Day): Row ensures result.span.last >= due { return (own = start, span = spanOf(start, due)) } fn row(")
#guard ids (passed "result.span.last >= due.last" "return rowOf(used, due.last)") == []
#guard ids (passed "result.span.last >= due.last - 1" "return rowOf(used, due.last)") == []
#guard ids (passed "result.span.last >= due.last" "return if used < today { rowOf(used, due.last) } else { rowOf(today, due.last) }") == []
#guard ids (passed "result.span.last >= due.last" "return rowOf(used, due.first)") == ["K5"]
#guard ids (passed "result.span.first >= due.last" "return rowOf(used, due.last)") == ["K5"]

-- The conformance example is checked as a whole program too.
private def partBounds : String := include_str "../../targets/conformance/examples/part_bounds.bm"

#guard (checkCommand "part_bounds.bm" partBounds).exit == 0
#guard (checkCommand "part_bounds.bm" (partBounds.replace "lastDay = later(milestone.day, today)" "lastDay = later(today, milestone.day)")).exit != 0

-- A pure entry can guarantee that its nested auction deadline is preserved.
private def auctionDeadline (nextDeadline : String) : String :=
  "type Tick: long op Tick: < type Phase: open | closed " ++
  "type Auction: (phase: Phase, deadline: Tick) type Reply: (auction: Auction) " ++
  "entry fn close(auction: Auction, now: Tick): Reply " ++
  "ensures result.auction.deadline == auction.deadline { " ++
  "return if now < auction.deadline { (auction = auction) } " ++
  "else { (auction = (phase = closed, deadline = " ++ nextDeadline ++ ")) } }"

#guard ids (auctionDeadline "auction.deadline") == []
#guard ids (auctionDeadline "now") == ["K5"]

end ButtermilkTest.Verification
