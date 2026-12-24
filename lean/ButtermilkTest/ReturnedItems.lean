import ButtermilkTest.Verification
import ButtermilkText.Command

/-! A guarantee for every item of the list a function returns (notebook:
reference/verification#a-guarantee-for-every-item-returned). -/

namespace ButtermilkTest.Verification

open ButtermilkText

/-- A program that uses all it declares. `f` returns rows, promises `promise` and has the body `body`. -/
private def made (promise body : String) : String :=
  "import std.lists { appendItem } type Day: int op Day: < type State: open | done | late(by: Day) op State: == " ++
  "type Task: (day: Day, own: Day, state: State) type Tasks: list<Task> " ++
  "type Row: (task: Task, day: Day, limit: Day) type Rows: list<Row> fn (items: Rows) append(item: Row): Rows { return appendItem(items, item) } " ++
  "fn later(a: Day, b: Day): Day ensures result >= a ensures result >= b { return if a < b { b } else { a } } " ++
  "fn due(task: Task, today: Day): Day ensures result >= task.day ensures result >= today when task.state == open " ++
  "{ return if task.state == open { later(task.day, today) } else { task.day } } " ++
  "fn planned(tasks: Tasks, today: Day): Rows ensures r.day >= today for r in result when r.task.state == open " ++
  "ensures r.day >= r.task.day for r in result ensures r.day == due(r.task, today) for r in result " ++
  "{ return for task in tasks with rows = [] { rows.append((task = task, day = due(task, today), limit = today)) } } " ++
  "fn f(tasks: Tasks, rows: Rows, today: Day, day: Day): Rows ensures " ++ promise ++
  " { let limit: Day = for row in rows with x = later(today, day) { later(x, row.day) } " ++ body ++ " } " ++
  "fn known(task: Task): Day { return match task.state { open => task.own done => task.day late => task.state.by } } " ++
  "entry fn run(tasks: Tasks, today: Day, day: Day): Day { return for row in f(tasks, planned(tasks, day), today, day) with x = day " ++
  "{ later(later(x, row.limit), later(row.day, known(row.task))) } }"

/-- One turn for each task, from `start`. -/
private def turn (body : String) (start := "[]") := "return for task in tasks with x = " ++ start ++ " { " ++ body ++ " }"
private def row (day : String) (task := "task") := "(task = " ++ task ++ ", day = " ++ day ++ ", limit = limit)"
private def add (day : String) := "x.append(" ++ row day ++ ")"
private def notBefore := "r.day >= r.task.day for r in result"
private def openToday := "r.day >= today for r in result when r.task.state == open"

-- What the item is given: an input, a helper that compares, a branch, a part of the turn's item.
#guard ids (made notBefore (turn (add "task.day"))) == []
#guard ids (made notBefore (turn (add "later(task.day, today)"))) == []
#guard ids (made notBefore (turn (add "if task.day < today { today } else { task.day }"))) == []
#guard ids (made "r.day >= today for r in result" (turn (add "later(task.day, today)"))) == []
#guard ids (made "r.day == r.task.day for r in result" (turn (add "task.day"))) == []
#guard ids (made "r.day <= today for r in result" (turn (add "if task.day < today { task.day } else { today }"))) == []
#guard ids (made notBefore (turn (add "task.own"))) == ["K5"]
#guard ids (made notBefore (turn (add "today"))) == ["K5"]
#guard ids (made "r.day > r.task.day for r in result" (turn (add "task.day"))) == ["K5"]
#guard ids (made "r.day >= today for r in result" (turn (add "due(task, today)"))) == ["K5"]

-- A condition on the item, met by a helper's own condition or by a branch.
#guard ids (made openToday (turn (add "due(task, today)"))) == []
#guard ids (made openToday (turn (add "if task.state == open { later(task.day, today) } else { task.own }"))) == []
#guard ids (made openToday (turn ("if task.state == open { " ++ add "today" ++ " } else { " ++ add "task.own" ++ " }"))) == []
#guard ids (made openToday (turn ("match task.state { open => " ++ add "today" ++ " done => " ++ add "task.own" ++ " late => x }"))) == []
#guard ids (made openToday (turn ("if task.state == open { x } else { " ++ add "task.own" ++ " }"))) == []
#guard ids (made openToday (turn ("if task.state == open { " ++ add "task.own" ++ " } else { " ++ add "today" ++ " }"))) == ["K5"]
#guard ids (made openToday (turn (add "if task.state == done { today } else { task.own }"))) == ["K5"]
#guard ids (made openToday (turn (add "due(task, day)"))) == ["K5"]
#guard ids (made "r.day >= today for r in result when r.task.state != done" (turn (add "due(task, today)"))) == ["K5"]
#guard ids (made "r.day >= today for r in result when r.task.state == open and r.task.own < day" (turn (add "due(task, today)"))) == []
#guard ids (made "r.day >= today for r in result when r.task.state == open or r.task.own < day" (turn (add "due(task, today)"))) == ["K5"]

-- A branch around the item shows the condition a helper's guarantee has.
#guard ids (made "r.day >= today for r in result" (turn ("if task.state == open { " ++ add "due(task, today)" ++ " } else { x }"))) == []
#guard ids (made "r.day >= today for r in result" (turn ("match task.state { open => " ++ add "due(task, today)" ++ " done => x late => x }"))) == []
#guard ids (made "r.day >= today for r in result" (turn ("if task.state == done { " ++ add "due(task, today)" ++ " } else { x }"))) == ["K5"]

-- A comparison with a call.
#guard ids (made "r.day >= due(r.task, today) for r in result" (turn (add "later(due(task, today), day)"))) == []
#guard ids (made "r.day >= due(r.task, today) for r in result" (turn (add "due(task, day)"))) == ["K5"]

-- A record's own parts, written out.
#guard ids (made "r.day >= r.task.day for r in result" (turn (add "task.day" |>.replace "task = task" "task = (day = today, own = day, state = open)"))) == ["K5"]
#guard ids (made "r.day >= r.task.day for r in result" (turn ("x.append(" ++ row "later(day, today)" "(day = today, own = task.own, state = done)" ++ ")"))) == []
#guard ids (made openToday (turn ("x.append(" ++ row "task.own" "(day = today, own = task.own, state = done)" ++ ")"))) == []
#guard ids (made openToday (turn ("x.append(" ++ row "task.own" "(day = today, own = task.own, state = late(by = day))" ++ ")"))) == []
#guard ids (made openToday (turn ("x.append(" ++ row "task.own" "(day = today, own = task.own, state = open)" ++ ")"))) == ["K5"]

-- What the list starts from and is made of: empty, written out, another function's, two appended, a local.
#guard ids (made openToday (turn (add "due(task, today)") "planned(tasks, today)")) == []
#guard ids (made openToday (turn (add "due(task, today)") "planned(tasks, day)")) == ["K5"]
#guard ids (made openToday (turn (add "due(task, today)") "rows")) == ["K5"]
#guard ids (made notBefore (turn (add "task.day") "planned(tasks, day)")) == []
#guard ids (made "r.day == due(r.task, today) for r in result" (turn (add "due(task, today)") "planned(tasks, today)")) == []
#guard ids (made openToday (turn (add "today" ++ ".append(" ++ row "limit" ++ ")"))) == ["K5"]
#guard ids (made openToday (turn (add "today" ++ ".append(" ++ row "due(task, today)" ++ ")"))) == []
#guard ids (made openToday ("let all: Rows = " ++ (turn (add "today")).drop 7 ++ " return if today < limit { all } else { [] }")) == []
#guard ids (made openToday ("let all: Rows = " ++ (turn (add "today")).drop 7 ++ " return if today < limit { all } else { rows }")) == ["K5"]

-- Items another list holds, kept where a branch shows the comparison.
#guard ids (made "r.day >= today for r in result" ("let none: Rows = " ++ (turn (add "today")).drop 7 ++
  " return for r in rows with x = none { if r.day < today { x } else { x.append(r) } }")) == []
#guard ids (made "r.day >= today for r in result" ("let none: Rows = " ++ (turn (add "today")).drop 7 ++
  " return for r in rows with x = none { if today < r.day { x } else { x.append(r) } }")) == ["K5"]

-- The names it may read.
#guard ids (made "result.day >= today for result in result" (turn (add "today"))) == ["K2"]
#guard ids (made "today >= today for today in result" (turn (add "today"))) == ["K2"]
#guard ids (made "r.day >= x.day for r in result" (turn (add "today"))) == ["K2"]
#guard ids (made "r.day >= today for r in result.count" (turn (add "today"))) == ["K2"]

/-- A caller of `g`, which promises its comparison only where the task is open. -/
private def passed (promise : String) (body := "due(task, today)") : String :=
  "type Day: int op Day: < type State: open | done op State: == type Task: (day: Day, state: State) " ++
  "fn due(task: Task, today: Day): Day ensures result >= today when task.state == open " ++
  "{ return if task.state == open { if task.day < today { today } else { task.day } } else { task.day } } " ++
  "fn f(task: Task, today: Day, day: Day): Day ensures " ++ promise ++ " { return if day < today { " ++ body ++ " } else { day } } " ++
  "entry fn run(task: Task, today: Day, day: Day): Day { return f(task, today, day) }"

-- A caller has a comparison under a condition where the function it calls does.
#guard ids (passed "result >= today when task.state == open") == []
#guard ids (passed "result >= today when task.state == open and task.day < day") == []
#guard ids (passed "result >= today when task.state == done") == ["K5"]
#guard ids (passed "result >= today when task.day < day" "if task.state == open { due(task, today) } else { today }") == []
#guard ids (passed "result >= today when task.day < day" "if task.state == open { today } else { due(task, today) }") == ["K5"]
#guard ids (passed "result >= today when task.state == open" "due(task, day)") == ["K5"]
#guard ids (passed "result >= today") == ["K2"]

end ButtermilkTest.Verification
