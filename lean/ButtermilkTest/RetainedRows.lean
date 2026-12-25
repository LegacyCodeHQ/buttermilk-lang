import ButtermilkText
import Buttermilk.RetainedRows

open Buttermilk Buttermilk.Verification

private def source (output : String) := "
import std.lists { appendItem }

type Id: int
op Id: ==
type Row: (key: Id)
type Rows: list<Row>
type State: (rows: Rows)
type Decision: add | keep

fn mayAppend(before: Rows, row: Row): Rows {
  let outcome: Decision = if row.key == 0 { keep } else { add }
  return match outcome {
    add => appendItem(before, row)
    keep => before
  }
}

fn turn(state: State, row: Row): State {
  let after: Rows = mayAppend(state.rows, row)
  return (rows = " ++ output ++ ")
}

entry fn apply(state: State): State {
  return for row in state.rows with acc = state { turn(acc, row) }
}
"

private def rule : InvariantFold.Rule := ⟨"state", [["rows"]], [["rows"]]⟩

private def verifies (output fn : String) : Bool :=
  match ButtermilkText.readProgram (source output) [] with
  | .error _ => false
  | .ok program =>
    let file := program.forIR
    (file.fnNamed? fn).any fun f =>
      RetainedRows.verifies file ⟨"key", ⟨0, 0⟩⟩
        (fun called => if called.name.text == "turn" then some rule else none) f rule

#guard verifies "after" "turn"
#guard verifies "after" "apply"
#guard !(verifies "[]" "turn")
#guard !(verifies "[]" "apply")
