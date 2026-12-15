import Lean.Elab.Term
import Buttermilk
import ButtermilkText

/-! Everything in the specification and the parser rests on Lean's three standard
axioms alone: nothing is assumed, and nothing is left unproved. A custom `axiom`, or
a `sorry` (which Lean records as the axiom `sorryAx`), fails this test. -/

open Lean in
run_elab do
  let env ← getEnv
  let ours := env.header.moduleNames.map fun m =>
    [`Buttermilk, `ButtermilkText].contains m.getRoot
  let mut todo : Array Name := #[]
  for (name, _) in env.constants.toList do
    if let some module := env.getModuleIdxFor? name then
      if ours[module.toNat]! then todo := todo.push name
  if todo.size < (20 : Nat) then throwError "too few declarations to be the whole package"
  -- Follow every constant used, in statements and proofs alike, down to the axioms.
  let mut seen : NameSet := {}
  while h : todo.size > 0 do
    let name := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains name then continue
    seen := seen.insert name
    let some info := env.find? name | throwError "{name} is used, and is not declared"
    if let .axiomInfo _ := info then
      unless #[`propext, `Classical.choice, `Quot.sound].contains name do
        throwError "the Lean package assumes {name}"
    todo := todo ++ info.type.getUsedConstants
    if let some value := info.value? (allowOpaque := true) then
      todo := todo ++ value.getUsedConstants
