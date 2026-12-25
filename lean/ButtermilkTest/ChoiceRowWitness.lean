import Buttermilk.ChoiceRowWitness
import ButtermilkText

open Buttermilk Buttermilk.Verification EachCondition

private def recognized (selected skipped : String) : Bool :=
  let source := "type Id: int
op Id: ==
type Row: (key: Id, other: Id)
type Rows: list<Row>
type Selection: noneFound | selected(id: Id, value: Id)
fn select(rows: Rows): Selection {
  return for row in rows with choice = noneFound {
    if row.key == row.other {
      " ++ selected ++ "
    } else {
      " ++ skipped ++ "
    }
  }
}
entry fn run(rows: Rows): Selection { return select(rows) }"
  let atStart (text : String) : Name := ⟨text, ⟨1, 1⟩⟩
  let plan : ChoiceRowWitness.Plan := ⟨atStart "rows", atStart "noneFound", atStart "selected",
    [(atStart "id", atStart "key"), (atStart "value", atStart "other")],
    .atom ⟨.item ["key"], signsOf .eq, .item ["other"]⟩⟩
  match ButtermilkText.readProgram source [] with
  | .error _ => false
  | .ok program => program.errors.isEmpty &&
    (program.forIR.fnNamed? "select").any (fun fn => ChoiceRowWitness.checks program.forIR fn plan)

#guard recognized "selected(id = row.key, value = row.other)" "choice"
#guard !recognized "selected(id = row.key, value = row.key)" "choice"
#guard !recognized "choice" "selected(id = row.key, value = row.other)"
