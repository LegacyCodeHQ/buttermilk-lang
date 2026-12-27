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

private def carriesWholeRow (hit : String) : String :=
  (source stop hit "batch")
    |>.replace "found(id: Id)" "found(picked: Row)"
    |>.replace "found(id = row.id)" "found(picked = row)"

private def checkedPair (text : String) : Bool :=
  match ButtermilkText.readProgram text [] with
  | .error _ => false
  | .ok program =>
    let file := program.forIR
    (file.fnNamed? "drain").any fun drain =>
      drain.claims.any fun claim =>
        Verification.RankedRecordDrain.proves_transfer_frame file drain claim
          ⟨["calendar", "confirmed"], { text := "id", position := ⟨1, 1⟩ }, ["confirmed"]⟩

private def pairedTurn (append : String) : String :=
  "(calendar = (waiting = erase(batch.calendar.waiting, choice.picked.id), confirmed = " ++ append ++ "), phase = active)"

private def exactAppend := "appendItem(batch.calendar.confirmed, choice.picked)"
private def rewrittenAppend := "appendItem(batch.calendar.confirmed, (id = choice.picked.id, item = 0))"
private def exactTransfer := carriesWholeRow (pairedTurn exactAppend)
private def withoutAppend := carriesWholeRow (pairedTurn "batch.calendar.confirmed")
private def rewrittenTransfer := carriesWholeRow (pairedTurn rewrittenAppend)

-- Exhaustion can still hold when the confirmed update is missing or writes
-- a different row. Neither case supplies a paired-transfer certificate.
#guard errors exactTransfer == []
#guard errors withoutAppend == []
#guard errors rewrittenTransfer == []
#guard checkedPair exactTransfer
#guard !checkedPair withoutAppend
#guard !checkedPair rewrittenTransfer

#guard !checkedPair (exactTransfer.replace "found(picked = row)" "found(picked = (id = row.id, item = 0))")
#guard !checkedPair (exactTransfer.replace "choice.picked.id), confirmed" "choice.picked.item), confirmed")
#guard !checkedPair (exactTransfer.replace "calendar = calendar, phase"
  "calendar = (calendar with confirmed = []), phase")

private def withoutConfirmedInput : String :=
  exactTransfer
    |>.replace "fn choose(waiting: Rows, confirmed: Rows, item: Id)" "fn choose(waiting: Rows, item: Id)"
    |>.replace "hasItem(confirmed, item) == no" "hasItem(waiting, item) == yes"
    |>.replace "batch.calendar.waiting, batch.calendar.confirmed, item" "batch.calendar.waiting, item"
    |>.replace "result.calendar.waiting, result.calendar.confirmed, item" "result.calendar.waiting, item"

private def changesConfirmedOnMiss : String :=
  withoutConfirmedInput.replace "(batch with phase = finished)"
    "(calendar = (waiting = batch.calendar.waiting, confirmed = []), phase = finished)"

-- The paired certificate also protects the confirmed list on a miss, even
-- when the selector reads only the queue and the context.
#guard errors withoutConfirmedInput == []
#guard errors changesConfirmedOnMiss == []
#guard checkedPair withoutConfirmedInput
#guard !checkedPair changesConfirmedOnMiss

private def conditionalTransfer : String :=
  (carriesWholeRow (pairedTurn "appendIfFree(batch.calendar.confirmed, choice.picked)"))
    |>.replace "fn choose(" "
fn available(confirmed: Rows, proposed: Row): Match {
  return hasItem(confirmed, proposed.item)
}

fn appendIfFree(confirmed: Rows, proposed: Row): Rows {
  let decision: Match = available(confirmed, proposed)
  return match decision {
    no => appendItem(confirmed, proposed)
    yes => confirmed
  }
}

fn choose("
    |>.replace "hasItem(confirmed, item) == no" "available(confirmed, row) == no"

private def withoutAvailability := conditionalTransfer.replace
  "available(confirmed, row) == no" "hasItem(confirmed, item) == yes"
private def availabilityOnAnotherList := conditionalTransfer.replace
  "available(confirmed, row) == no" "hasItem(confirmed, item) == yes and available(waiting, row) == no"
private def availabilityWithoutAppend := conditionalTransfer.replace
  "no => appendItem(confirmed, proposed)" "no => confirmed"

#guard errors conditionalTransfer == []
#guard checkedPair conditionalTransfer
#guard errors withoutAvailability == []
#guard errors availabilityOnAnotherList == []
#guard !checkedPair withoutAvailability
#guard !checkedPair availabilityOnAnotherList
#guard !checkedPair availabilityWithoutAppend

private def boundConditionalTransfer : String :=
  conditionalTransfer.replace (pairedTurn "appendIfFree(batch.calendar.confirmed, choice.picked)") "{
    let key: Id = choice.picked.id
    let confirmed: Rows = appendIfFree(batch.calendar.confirmed, choice.picked)
    (calendar = (waiting = erase(batch.calendar.waiting, key), confirmed = confirmed), phase = active)
  }"

#guard errors boundConditionalTransfer == []
#guard checkedPair boundConditionalTransfer
#guard !checkedPair (boundConditionalTransfer.replace "available(confirmed, row) == no" "available(confirmed, row) == yes")
#guard !checkedPair (boundConditionalTransfer.replace "decision: Match = available(confirmed, proposed)"
  "decision: Match = available(confirmed, (id = proposed.id, item = 0))")
#guard !checkedPair (boundConditionalTransfer.replace "no => appendItem(confirmed, proposed)"
  "no => appendItem(confirmed, (id = proposed.id, item = 0))")
#guard !checkedPair (boundConditionalTransfer.replace "let confirmed: Rows = appendIfFree(batch.calendar.confirmed, choice.picked)"
  "let confirmed: Rows = batch.calendar.confirmed")

private def reportedTransfer := boundConditionalTransfer ++ "
type ReportKeys: list<Id>
type Count: int
op Count: <, -, +
type KeyReport: (skip: Count, ids: ReportKeys)
type ReportedBatch: (calendar: Calendar, promoted: ReportKeys)

fn reportedSince(before: Rows, after: Rows): ReportKeys {
  let prefixSize: Count = for row in before with count = 0 { count + 1 }
  let report: KeyReport = for row in after with tally = (skip = prefixSize, ids = []) {
    if 0 < tally.skip {
      (tally with skip = tally.skip - 1)
    } else {
      (tally with ids = appendItem(tally.ids, row.id))
    }
  }
  return report.ids
}

fn waitingAfter(before: Rows, report: ReportKeys): Rows {
  return for key in report with waiting = before { erase(waiting, key) }
}

fn prepare(calendar: Calendar, cancelled: Id): Calendar {
  return (calendar with confirmed = erase(calendar.confirmed, cancelled))
}

fn promoteWaiting(calendar: Calendar, item: Id): ReportedBatch {
  let drained: Batch = drain(calendar, item)
  return (calendar = drained.calendar, promoted = reportedSince(calendar.confirmed, drained.calendar.confirmed))
}

fn cancelBatch(calendar: Calendar, key: Id): ReportedBatch
  ensures result.calendar.waiting == waitingAfter(calendar.waiting, result.promoted)
{
  let remaining: Calendar = prepare(calendar, key)
  return promoteWaiting(remaining, key)
}

entry fn runCancel(calendar: Calendar, key: Id): ReportedBatch { return cancelBatch(calendar, key) }
"

#guard errors reportedTransfer == []
#guard errors (reportedTransfer.replace "if 0 < tally.skip" "if 1 < tally.skip") == ["K5"]
#guard errors (reportedTransfer.replace "erase(waiting, key)" "erase(waiting, 0)") == ["K5"]
#guard errors (reportedTransfer.replace "return promoteWaiting(remaining, key)"
  "let changed: ReportedBatch = promoteWaiting(remaining, key)
   return (calendar = (changed.calendar with waiting = erase(changed.calendar.waiting, key)), promoted = changed.promoted)") == ["K5"]

private def selectedReplay := reportedTransfer ++ "
type Release: keepsTime | releasesTime

fn finish(prepared: Calendar, release: Release, item: Id): ReportedBatch
  ensures result.calendar.waiting == waitingAfter(prepared.waiting, result.promoted) when release == releasesTime
  ensures result.calendar.waiting == prepared.waiting when release == keepsTime
  ensures result.promoted == [] when release == keepsTime
{
  return match release {
    keepsTime => (calendar = prepared, promoted = [])
    releasesTime => promoteWaiting(prepared, item)
  }
}

entry fn runFinish(prepared: Calendar, release: Release, item: Id): ReportedBatch {
  return finish(prepared, release, item)
}
"

#guard errors selectedReplay == []
#guard errors (selectedReplay.replace "waitingAfter(prepared.waiting, result.promoted)"
  "waitingAfter(prepared.confirmed, result.promoted)") == ["K5"]
#guard errors (selectedReplay.replace "prepared.waiting when release == keepsTime"
  "prepared.waiting when release == releasesTime") == ["K5"]
#guard errors (selectedReplay.replace "keepsTime => (calendar = prepared, promoted = [])"
  "keepsTime => (calendar = prepared, promoted = [1])") == ["K5"]
