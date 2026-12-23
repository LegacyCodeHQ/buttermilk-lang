import ButtermilkTest.Verification
import ButtermilkText.Command

/-! A comparison with a call (notebook: reference/verification#a-comparison-with-a-call). -/

namespace ButtermilkTest.Verification

open ButtermilkText

/-- A program that uses all it declares. `f` takes `params`, promises `promise` and has the body `body`. -/
private def against (promise body : String) (params := "task: Task, today: Day") (passed := "task, today") : String :=
  "type Day: int op Day: < type State: open | done op State: == type Tasks: list<Task> type Task: (due: Day, extra: Day, state: State) " ++
  "fn later(a: Day, b: Day): Day ensures result >= a ensures result >= b { return if a < b { b } else { a } } " ++
  "fn workDone(task: Task, today: Day): Day { return if today < task.extra { task.extra } else { today } } " ++
  "fn other(task: Task, today: Day): Day { return if task.due < today { task.due } else { task.extra } } " ++
  "fn known(task: Task, today: Day): Day ensures result >= workDone(task, today) { return later(task.due, workDone(task, today)) } " ++
  "fn f(" ++ params ++ "): Day ensures " ++ promise ++ " { " ++ body ++ " } " ++
  "entry fn run(task: Task, tasks: Tasks, today: Day): Day { let s: Day = if task.state == open { f(" ++ passed ++ ") } " ++
  "else { later(known(task, today), other(task, today)) } return for t in tasks with x = s { later(x, t.due) } }"

private def looped (promise body : String) : String := against promise body "task: Task, tasks: Tasks, today: Day" "task, tasks, today"

private def work := "result >= workDone(task, today)"
private def whenOpen := work ++ " when task.state == open"

-- The result is the call, or compares with it.
#guard ids (against work "return workDone(task, today)") == []
#guard ids (against work "return later(task.due, workDone(task, today))") == []
#guard ids (against work "return later(later(today, workDone(task, today)), task.due)") == []
#guard ids (against "result == workDone(task, today)" "return workDone(task, today)") == []
#guard ids (against "result >= workDone(task, 3)" "return later(today, workDone(task, 3))") == []

-- Through a local, for the call or an argument of it, and on every branch.
#guard ids (against work "let d: Day = workDone(task, today) return later(d, task.due)") == []
#guard ids (against work "let d: Day = workDone(task, today) return if d < task.due { task.due } else { d }") == []
#guard ids (against work "let t: Day = today return later(task.due, workDone(task, t))") == []
#guard ids (against work "return if task.due < today { later(task.due, workDone(task, today)) } else { workDone(task, today) }") == []

-- A loop keeps what it starts from.
#guard ids (looped work "return for t in tasks with x = workDone(task, today) { later(x, t.due) }") == []
#guard ids (looped work "let m: Day = for t in tasks with x = today { later(x, t.due) } return later(m, workDone(task, today))") == []

-- A called function's own guarantee is passed on.
#guard ids (against work "return known(task, today)") == []
#guard ids (against work "return later(task.due, known(task, today))") == []

-- Under a condition, on the branches it does not rule out.
#guard ids (against whenOpen "return if task.state == open { later(task.due, workDone(task, today)) } else { task.due }") == []
#guard ids (against whenOpen "return match task.state { open => known(task, today) done => today }") == []

-- Refused: no call, other arguments, another function, or a comparison that does not follow.
#guard ids (against work "return later(task.due, today)") == ["K5"]
#guard ids (against work "return later(today, workDone(task, task.due))") == ["K5"]
#guard ids (against work "return later(today, other(task, today))") == ["K5"]
#guard ids (against "result >= workDone(task, 3)" "return later(today, workDone(task, 4))") == ["K5"]
#guard ids (against "result >= workDone(task, task.due)" "return known(task, today)") == ["K5"]
#guard ids (against "result > workDone(task, today)" "return later(task.due, workDone(task, today))") == ["K5"]
#guard ids (against "result <= workDone(task, today)" "return later(task.due, workDone(task, today))") == ["K5"]
#guard ids (against "result == workDone(task, today)" "return later(task.due, workDone(task, today))") == ["K5"]
#guard ids (against "result >= workDone(task, result)" "return later(task.due, workDone(task, today))") == ["K5"]
#guard ids (against work "return if task.due < today { workDone(task, today) } else { today }") == ["K5"]
#guard ids (against whenOpen "return if task.state == open { task.due } else { workDone(task, today) }") == ["K5"]
#guard ids (looped work "return for t in tasks with x = workDone(task, today) { t.due }") == ["K5"]

private def remaining : String := include_str "../../targets/conformance/examples/remaining_work.bm"

#guard (checkCommand "remaining_work.bm" remaining).exit == 0

end ButtermilkTest.Verification
