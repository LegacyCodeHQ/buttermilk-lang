import ButtermilkText

open Buttermilk

private def source (miss hit finished : String) : String :=
  "import std.lists { appendItem }

type Id: int
op Id: ==
type Rows: list<Row>
type Row: (id: Id, item: Id)
type Calendar: (waiting: Rows, confirmed: Rows)
type Phase: active | finished
type Batch: (calendar: Calendar, phase: Phase)
type Choice: missing | found(id: Id)
type Match: yes | no
op Match: ==

fn hasItem(rows: Rows, item: Id): Match {
  return for row in rows with foundItem = no {
    if row.item == item { yes } else { foundItem }
  }
}

fn choose(waiting: Rows, confirmed: Rows, item: Id): Choice {
  return for row in waiting with choice = missing {
    if row.item == item and hasItem(confirmed, item) == no {
      found(id = row.id)
    } else {
      choice
    }
  }
}

fn erase(rows: Rows, id: Id): Rows {
  return for row in rows with kept = [] {
    if row.id == id { kept } else { appendItem(kept, row) }
  }
}

fn turn(batch: Batch, item: Id): Batch {
  return match batch.phase {
    finished => " ++ finished ++ "
    active => {
      let choice: Choice = choose(batch.calendar.waiting, batch.calendar.confirmed, item)
      match choice {
        missing => " ++ miss ++ "
        found => " ++ hit ++ "
      }
    }
  }
}

fn drain(calendar: Calendar, item: Id): Batch
  ensures choose(result.calendar.waiting, result.calendar.confirmed, item) == missing
{
  return for opportunity in calendar.waiting with batch = (calendar = calendar, phase = active) {
    turn(batch, item)
  }
}
entry fn run(calendar: Calendar, item: Id): Batch { return drain(calendar, item) }
"

private def errors (text : String) : List String :=
  match ButtermilkText.readProgram text [] with
  | .error _ => ["parse"]
  | .ok program => program.errors.map (·.id.code)

private def advance (key phase : String) : String :=
  "(calendar = (waiting = erase(batch.calendar.waiting, " ++ key ++
    "), confirmed = appendItem(batch.calendar.confirmed, (id = choice.id, item = item))), phase = " ++ phase ++ ")"

private def stop := "(batch with phase = finished)"

#guard errors (source stop (advance "choice.id" "active") "batch") == []
#guard errors (source stop (advance "choice.id" "finished") "batch") == ["K5"]
#guard errors (source stop (advance "item" "active") "batch") == ["K5"]
#guard errors (source stop (advance "choice.id" "active")
  "(batch with calendar = (batch.calendar with confirmed = []))") == ["K5"]

private def transfer (key : String) : String :=
  "{ let selected: Row = (id = " ++ key ++ ", item = choice.id)\n" ++
    "(calendar = (waiting = erase(batch.calendar.waiting, selected.id), " ++
    "confirmed = appendItem(batch.calendar.confirmed, selected)), phase = active) }"

#guard errors (source stop (transfer "choice.id") "batch") == []
#guard errors (source stop (transfer "item") "batch") == ["K5"]
