import Buttermilk.ChoiceKeyOrigin
import ButtermilkText

open Buttermilk Buttermilk.Verification

private def sourceFor (payload : String) : String :=
  "type Id: int
op Id: ==
type Row: (key: Id, other: Id)
type Rows: list<Row>
type Selection: noneFound | selected(id: Id)
fn select(rows: Rows): Selection {
  return for row in rows with choice = noneFound {
    match choice {
      noneFound => if row.key == row.other { choice } else { selected(id = " ++ payload ++ ") }
      selected => selected(id = choice.id)
    }
  }
}
entry fn run(rows: Rows): Selection { return select(rows) }"

private def recognized (payload : String) : Bool :=
  let name (text : String) : Name := ⟨text, ⟨1, 1⟩⟩
  let plan : ChoiceKeyOrigin.Plan := ⟨name "rows", name "key", name "id"⟩
  match ButtermilkText.readProgram (sourceFor payload) [] with
  | .error _ => false
  | .ok program => program.errors.isEmpty &&
    (program.forIR.fnNamed? "select").any (fun fn => ChoiceKeyOrigin.checks program.forIR fn plan)

#guard recognized "row.key"
#guard !recognized "row.other"
#guard !recognized "0"
