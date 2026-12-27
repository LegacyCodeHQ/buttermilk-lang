import ButtermilkText

open Buttermilk

private def source : String := "
type Amount: int
op Amount: <
type Phase: ready | denied
type Prepared: (value: Amount, phase: Phase)
type Attempt: accepted(value: Amount) | rejected(original: Amount)

fn prepare(amount: Amount, limit: Amount): Prepared {
  return if amount < limit {
    (value = amount, phase = ready)
  } else {
    (value = amount, phase = denied)
  }
}

fn finish(amount: Amount): Amount {
  return amount
}

fn expected(amount: Amount, substitute: Amount): Attempt {
  let prepared: Prepared = prepare(amount, substitute)
  let finished: Amount = finish(prepared.value)
  return accepted(value = finished)
}

fn route(amount: Amount, substitute: Amount): Attempt
  ensures result == expected(amount, substitute) when result == accepted
{
  let prepared: Prepared = prepare(amount, substitute)
  return match prepared.phase {
    ready => {
      let finished: Amount = finish(prepared.value)
      accepted(value = finished)
    }
    denied => rejected(original = amount)
  }
}

entry fn run(amount: Amount, substitute: Amount): Attempt {
  return route(amount, substitute)
}

entry fn reject(amount: Amount): Attempt {
  return rejected(original = amount)
}
"

private def errors (text : String) : List String :=
  match ButtermilkText.readProgram text [] with
  | .error _ => ["parse"]
  | .ok program => program.errors.map (·.id.code)

#guard errors source == []
#guard errors (source.replace "      let finished: Amount = finish(prepared.value)"
  "      let finished: Amount = finish(substitute)") == ["K5"]
#guard errors (source.replace "      accepted(value = finished)" "      accepted(value = finish(finished))") == ["K5"]
#guard errors (source.replace "denied => rejected(original = amount)" "denied => accepted(value = amount)") == ["K5"]
#guard errors (source.replace "expected(amount, substitute) when" "expected(substitute, amount) when") == ["K5"]

private def fieldReplay : String := "
import std.lists { appendItem }
type Id: int
op Id: ==
type Row: (id: Id, window: Id)
type Rows: list<Row>
type Phase: ready | denied
type Prepared: (queue: Rows, phase: Phase)
fn erase(rows: Rows, id: Id): Rows {
  return for row in rows with kept = [] {
    if row.id == id { kept } else { appendItem(kept, row) }
  }
}
fn prepare(rows: Rows, chosen: Row, window: Id): Prepared
  ensures result.queue == erase(rows, chosen.id) when result.phase == ready
{
  return if chosen.window == window {
    (queue = rows, phase = denied)
  } else {
    let replacement: Row = (id = chosen.id, window = window)
    (queue = erase(rows, replacement.id), phase = ready)
  }
}
entry fn run(rows: Rows, chosen: Row, window: Id): Prepared {
  return prepare(rows, chosen, window)
}
"

#guard errors fieldReplay == []
#guard errors (fieldReplay.replace "id = chosen.id, window = window" "id = window, window = window") == ["K5"]
#guard errors (fieldReplay.replace "erase(rows, replacement.id)" "erase(erase(rows, replacement.id), window)") == ["K5"]
#guard errors (fieldReplay.replace "when result.phase == ready" "when result.phase == denied") == ["K5"]
