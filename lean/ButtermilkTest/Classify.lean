import ButtermilkText
open Buttermilk

private def checkedClassification (seed miss spec : String) : Bool :=
  let source := "type Kind: minor | important | urgent
type Name: string
type Row: (name: Name, kind: Kind)
type Rows: list<Row>
entry fn label(row: Row): Name {
  return row.name
}
type State: empty | ordinary | hit
entry fn classifyRows(rows: Rows): State {
  return for row in rows with state = " ++ seed ++ " {
    let kind: Kind = row.kind
    match kind {
      important => hit
      urgent => hit
      minor => match state {
        empty => ordinary
        ordinary => ordinary
        hit => " ++ miss ++ "
      }
    }
  }
}
"
  match ButtermilkText.readProgram source [] with
  | .error _ => false
  | .ok p => p.errors.isEmpty && (ButtermilkText.Equations.verify p.forIR spec).isOk

private def spec := r#"[["classify","classifyRows","kind",["empty","ordinary","hit"],["important","urgent"]]]"#

#guard checkedClassification "empty" "hit" spec
#guard !checkedClassification "ordinary" "hit" spec
#guard !checkedClassification "empty" "ordinary" spec
#guard !checkedClassification "empty" "hit" (spec.replace "urgent" "minor")
#guard !checkedClassification "empty" "hit" (spec.replace "urgent" "important")
#guard !checkedClassification "empty" "hit" (spec.replace "urgent" "missing")
#guard !checkedClassification "empty" "hit" (spec.replace "ordinary" "empty")
#guard !checkedClassification "empty" "hit" (spec.replace "kind" "name")
