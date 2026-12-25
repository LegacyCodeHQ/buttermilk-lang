import ButtermilkText

open Buttermilk

private def source (selectionSeed step : String) : String :=
  "import std.lists { appendItem }

type Id: int
op Id: ==
type Stage: ready | blocked
op Stage: ==
type Task: (key: Id, stage: Stage)
type Tasks: list<Task>
type Selection: missing | selected(id: Id)

fn choose(tasks: Tasks): Selection {
  return for task in tasks with selectedTask = " ++ selectionSeed ++ " {
    if task.stage == ready {
      selected(id = task.key)
    } else {
      selectedTask
    }
  }
}

fn erase(tasks: Tasks, key: Id): Tasks {
  return for task in tasks with kept = [] {
    if task.key == key {
      kept
    } else {
      appendItem(kept, task)
    }
  }
}

fn drain(tasks: Tasks): Tasks
  ensures choose(result) == missing
{
  return for opportunity in tasks with pending = tasks {
    let choice: Selection = choose(pending)
    match choice {
      missing => pending
      selected => " ++ step ++ "
    }
  }
}

entry fn run(tasks: Tasks): Tasks { return drain(tasks) }
"

private def errors (text : String) : List String :=
  match ButtermilkText.readProgram text [] with
  | .error _ => ["parse"]
  | .ok program => program.errors.map (·.id.code)

#guard errors (source "missing" "erase(pending, choice.id)") == []
#guard errors (source "missing" "if choice.id == 0 { pending } else { erase(pending, choice.id) }") == ["K5"]
#guard errors (source "missing" "erase(tasks, choice.id)") == ["K5"]
#guard errors (source "missing" "if choice.id == 0 { erase(pending, 1) } else { erase(pending, choice.id) }") == ["K5"]
