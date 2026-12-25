import Buttermilk.KeyedDisjointClaim
import ButtermilkText

open Buttermilk

private def source (key waitingOut : String) : String :=
  "import std.lists { appendItem }

type Id: int
op Id: ==, <
type Row: (id: Id, other: Id)
type Rows: list<Row>
type Calendar: (confirmed: Rows, waiting: Rows)
type Presence: missing | present
type Audit: disjoint | shared
type Approval: accept | reject

fn contains(rows: Rows, id: Id): Presence {
  return for row in rows with seen = missing {
    if row.id == id { present } else { seen }
  }
}

fn audit(confirmed: Rows, waiting: Rows): Audit {
  return for row in waiting with status = disjoint {
    let seen: Presence = contains(confirmed, row.id)
    match seen {
      missing => status
      present => shared
    }
  }
}

fn erase(rows: Rows, id: Id): Rows {
  return for row in rows with kept = [] {
    if row.id == id { kept } else { appendItem(kept, row) }
  }
}

fn allow(row: Row): Approval {
  return if row.id < row.other { accept } else { reject }
}

fn appendIfAllowed(rows: Rows, row: Row): Rows {
  let decision: Approval = allow(row)
  return match decision {
    accept => appendItem(rows, row)
    reject => rows
  }
}

fn transfer(calendar: Calendar, row: Row, approval: Approval): Calendar
  ensures audit(result.confirmed, result.waiting) == disjoint when audit(calendar.confirmed, calendar.waiting) == disjoint
{
  return match approval {
    reject => calendar
    accept => {
      let confirmed: Rows = appendIfAllowed(calendar.confirmed, row)
      let waiting: Rows = " ++ waitingOut ++ "
      if row.id < row.other {
        (confirmed = confirmed, waiting = waiting)
      } else {
        calendar
      }
    }
  }
}

entry fn eraseForProbe(rows: Rows, id: Id): Rows { return erase(rows, id) }

entry fn run(calendar: Calendar, row: Row, approval: Approval): Calendar {
  return transfer(calendar, row, approval)
}
" |>.replace "$KEY" key

private def errors (src : String) : List String :=
  match ButtermilkText.readProgram src [] with
  | .error _ => ["parse"]
  | .ok program => program.errors.map (·.id.code)

private def good : String := source "row.id" "erase(calendar.waiting, $KEY)"

#guard errors good == []
#guard errors (source "row.id" "calendar.waiting") == ["K5"]
#guard errors (source "row.other" "erase(calendar.waiting, $KEY)") == ["K5"]
#guard errors (source "row.id" "erase(calendar.confirmed, $KEY)") == ["K5"]
#guard errors (good.replace "missing => status" "missing => disjoint") == ["K5"]

private def repeated (calendar : String) : String :=
  good.replace
    "entry fn run(calendar: Calendar, row: Row, approval: Approval): Calendar {
  return transfer(calendar, row, approval)
}"
    ("type Batch: (calendar: Calendar)
fn turn(batch: Batch, row: Row, approval: Approval): Batch
  ensures audit(result.calendar.confirmed, result.calendar.waiting) == disjoint when audit(batch.calendar.confirmed, batch.calendar.waiting) == disjoint
{
  let updated: Calendar = transfer(batch.calendar, row, approval)
  return (calendar = " ++ calendar ++ ")
}
fn repeat(calendar: Calendar, ticks: Rows, approval: Approval): Batch
  ensures audit(result.calendar.confirmed, result.calendar.waiting) == disjoint when audit(calendar.confirmed, calendar.waiting) == disjoint
{
  return for tick in ticks with batch = (calendar = calendar) { turn(batch, tick, approval) }
}
entry fn run(calendar: Calendar, ticks: Rows, approval: Approval): Batch { return repeat(calendar, ticks, approval) }")

#guard errors (repeated "updated") == []
#guard errors (repeated "(confirmed = updated.confirmed, waiting = batch.calendar.waiting)") == ["K5", "K5"]
