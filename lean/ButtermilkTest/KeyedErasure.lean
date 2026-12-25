import Buttermilk.KeyedErasure
import ButtermilkText

open Buttermilk

private def accepts (comparison : String) (whenEqual : String := "kept")
    (whenDifferent : String := "appendItem(kept, row)") : Bool :=
  let source := "import std.lists { appendItem }

type BookingId: int
op BookingId: ==
type Row: (id: BookingId, other: BookingId)
type Rows: list<Row>
fn remove(rows: Rows, id: BookingId): Rows
  ensures keptRow.id != id for keptRow in result
{
  return for row in rows with kept = [] {
    if " ++ comparison ++ " {
      " ++ whenEqual ++ "
    } else {
      " ++ whenDifferent ++ "
    }
  }
}
entry fn run(rows: Rows, id: BookingId): Rows {
  return remove(rows, id)
}"
  let pos : Position := ⟨1, 1⟩
  let plan : KeyedErasure.Plan := ⟨⟨"rows", pos⟩, ⟨"id", pos⟩, ⟨"id", pos⟩⟩
  match ButtermilkText.readProgram source [] with
  | .error _ => false
  | .ok p => p.errors.isEmpty &&
    (p.forIR.fnNamed? "remove").any (fun f => KeyedErasure.checks p.forIR f plan)

#guard accepts "row.id == id"
#guard !accepts "row.other == id"
#guard !accepts "row.id == id" "appendItem(kept, row)" "kept"
