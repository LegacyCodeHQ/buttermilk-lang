import Buttermilk.ProjectedValue
import ButtermilkText

open Buttermilk Buttermilk.Verification

private def copied : Option RelationalGuards.Path := do
  let source := "type Id: int
type Queue: list<Id>
type Calendar: (waiting: Queue)
type Phase: checking | exhausted
type Batch: (calendar: Calendar, phase: Phase)
entry fn setup(calendar: Calendar): Batch {
  return (calendar = calendar, phase = checking)
}"
  let program ← (ButtermilkText.readProgram source []).toOption
  let file := program.forIR
  let fn ← file.fnNamed? "setup"
  ProjectedValue.copiedPath file fn.result.text fn.returnValue
    [⟨"calendar", ⟨0, 0⟩⟩, ⟨"waiting", ⟨0, 0⟩⟩]

#guard copied.map (fun path => (path.root, path.parts)) == some ("calendar", ["waiting"])
