import ButtermilkTest.Verification
import ButtermilkText.Command

/-! A comparison under a condition (notebook: reference/verification#a-comparison-under-a-condition). -/

namespace ButtermilkTest.Verification

open ButtermilkText

/-- A program that uses all it declares. `f` promises `promise` and has the body `body`. -/
private def under (promise body : String) : String :=
  "type Day: int op Day: < type State: open | late | done op State: == type Task: (due: Day, state: State) type Tasks: list<Task> " ++
  "type Work: (day: Day, own: Day, state: State, tasks: Tasks) " ++
  "fn later(a: Day, b: Day): Day ensures result >= a ensures result >= b { return if a < b { b } else { a } } " ++
  "fn dueBy(task: Task, day: Day): Day { return if task.state == late { day } else { task.due } } " ++
  "fn g(work: Work, day: Day): Day ensures result >= t.due for t in work.tasks when t.state == open " ++
  "ensures result >= dueBy(t, work.day) for t in work.tasks ensures result >= day " ++
  "{ return for t in work.tasks with x = day { later(later(x, t.due), dueBy(t, work.day)) } } " ++
  "fn f(work: Work, today: Day): Day ensures " ++ promise ++ " { " ++ body ++ " } " ++
  "entry fn run(work: Work, today: Day): Day { let a: Day = later(work.day, work.own) " ++
  "return if work.state == open { later(f(work, today), g(work, a)) } else { a } }"

private def day := "result >= today when work.state == open"
private def split (first second : String) := "return if work.state == open { " ++ first ++ " } else { " ++ second ++ " }"
private def arms (first second third : String) :=
  "return match work.state { open => " ++ first ++ " late => " ++ second ++ " done => " ++ third ++ " }"

-- A branch the condition rules out owes nothing, tested by `if`, `match`, a local, and joined tests.
#guard ids (under day (split "later(work.day, today)" "work.day")) == []
#guard ids (under day (arms "today" "work.day" "work.own")) == []
#guard ids (under day "return if work.state == done { work.day } else { later(work.own, today) }") == []
#guard ids (under day "let s: State = work.state return if s == open { today } else { work.day }") == []
#guard ids (under day "let d: Day = later(work.day, today) return if work.state == open { d } else { work.day }") == []
#guard ids (under "result == work.day when work.state == done" (arms "today" "today" "work.day")) == []
#guard ids (under "result >= today when work.state != done" (arms "today" "later(work.day, today)" "work.day")) == []
#guard ids (under "result >= today when work.state == open and work.day < work.own" (split "later(work.day, today)" "work.day")) == []
#guard ids (under "result >= today when work.state == open and work.day < work.own"
  "return if work.state == open and work.day < work.own { today } else { work.day }") == []
#guard ids (under "result >= today when work.state == open or work.state == late" (arms "today" "today" "work.day")) == []
#guard ids (under "result >= today when work.day < work.own" "return if work.day < work.own { later(today, work.day) } else { work.day }") == []

-- A branch the condition does not rule out has to have it.
#guard ids (under day (split "work.day" "later(work.day, today)")) == ["K5"]
#guard ids (under day (arms "work.day" "today" "today")) == ["K5"]
#guard ids (under day "return if work.state == late { today } else { work.day }") == ["K5"]
#guard ids (under day "return if work.day < work.own { today } else { work.day }") == ["K5"]
#guard ids (under "result >= today when work.state != done" (arms "today" "work.day" "work.day")) == ["K5"]
#guard ids (under "result >= today when work.state == open or work.state == late" (split "today" "work.day")) == ["K5"]
#guard ids (under "result == today when work.state == open" (split "later(work.day, today)" "work.day")) == ["K5"]
#guard ids (under "result >= today when work.state == shut" (split "today" "work.day")) == ["K2"]
#guard ids (under "result >= today when other.state == open" (split "today" "work.day")) == ["K2"]

-- A guarantee about a list, owed for some inputs alone.
#guard ids (under "result >= t.due for t in work.tasks when t.state == open and work.state == open" (split "g(work, today)" "work.day")) == []
#guard ids (under "result >= t.due for t in work.tasks when t.state == open and work.state == open"
  (arms "g(work, today)" "today" "work.day")) == []
#guard ids (under "result >= t.due for t in work.tasks when t.state == open" (split "g(work, today)" "work.day")) == ["K5"]
#guard ids (under "result >= t.due for t in work.tasks when t.state == open and work.state == done" (split "g(work, today)" "work.day")) == ["K5"]

-- A call that a called function's guarantee compares with, given the same arguments.
#guard ids (under "result >= dueBy(t, work.day) for t in work.tasks when work.state == open" (split "g(work, today)" "work.day")) == []
#guard ids (under "result >= dueBy(t, work.day) for t in work.tasks" "return later(g(work, today), work.day)") == []
#guard ids (under "result >= dueBy(t, work.own) for t in work.tasks" "return g(work, today)") == ["K5"]
#guard ids (under "result > dueBy(t, work.day) for t in work.tasks" "return g(work, today)") == ["K5"]

private def headings : String := include_str "../../targets/conformance/examples/owed_branches.bm"

#guard (checkCommand "owed_branches.bm" headings).exit == 0
#guard (checkCommand "owed_branches.bm" (headings.replace "done => milestone.day" "done => today")).exit != 0

end ButtermilkTest.Verification
