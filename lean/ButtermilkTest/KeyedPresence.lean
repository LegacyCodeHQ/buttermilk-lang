import Buttermilk.KeyedPresence
import ButtermilkText

open Buttermilk

private def probed (comparison alternative : String) : Bool :=
  let source := "type Id: int
op Id: ==
type Row: (id: Id, unrelated: Id)
type Rows: list<Row>
type Presence: missing | present
fn lookup(rows: Rows, key: Id): Presence {
  return for row in rows with seen = missing {
    if " ++ comparison ++ " { present } else { " ++ alternative ++ " }
  }
}
entry fn probe(rows: Rows, key: Id): Presence { return lookup(rows, key) }
entry fn compare(row: Row): Presence {
  return if row.id == row.unrelated { present } else { missing }
}
"
  let pos : Position := ⟨1, 1⟩
  let plan : KeyedPresence.Plan := ⟨⟨⟨"rows", pos⟩, ⟨"key", pos⟩, ⟨"id", pos⟩⟩, "present", "missing"⟩
  match ButtermilkText.readProgram source [] with
  | .error _ => false
  | .ok p => p.errors.isEmpty &&
    (p.forIR.fnNamed? "lookup").any (fun f => KeyedPresence.checks p.forIR f plan)

#guard probed "row.id == key" "seen"
#guard !probed "row.unrelated == key" "seen"
#guard !probed "row.id == key" "missing"
