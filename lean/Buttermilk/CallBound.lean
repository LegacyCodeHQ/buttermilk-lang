import Buttermilk.IR

namespace Buttermilk.CallBound
open IR

abbrev Select := String → String → Bool

def count (pick : Select) (calls : List Call) :=
  (calls.filter fun c => pick c.contract c.operation).length

/-- Every completed execution respects the bound, for any environment and replies. -/
def Bound (pick : Select) (steps : List IR.Step) (n : Nat) :=
  ∀ {p a ret env calls result}, RunsBodyIR p a ret env steps calls result → count pick calls ≤ n

/-- Repeating a body that makes no selected calls still makes none. -/
private theorem repeatZero {pick : Select} {steps : List IR.Step} (zero : Bound pick steps 0)
    {p a env item acc ret cursor seed calls result}
    (h : RunsFoldIR p a env item acc steps ret cursor seed calls result) :
    count pick calls ≤ 0 := by
  revert zero
  induction h using RunsFoldIR.rec (motive_1 := fun _ _ _ _ _ _ => True) with
  | done => simp [count]
  | next _ first _ _ ih =>
    intro zero
    have b := Nat.add_le_add (zero first) (ih zero)
    simpa [count] using b
  | _ => trivial

abbrev Check (pick : Select) (steps : List IR.Step) :=
  Except String { n : Nat // Bound pick steps n }

abbrev Arm := String × List IR.Step × Expr

private def alternatives (pick : Select) (check : ∀ steps, Check pick steps) :
    (arms : List Arm) → Except String { n : Nat // ∀ arm ∈ arms, Bound pick arm.2.1 n }
  | [] => pure ⟨0, by simp⟩
  | arm :: arms => do
    let x ← check arm.2.1
    let y ← alternatives pick check arms
    return ⟨max x.val y.val, fun one mem => by
      intro p a ret env calls result run
      rcases List.mem_cons.mp mem with eq | tail
      · subst one
        exact Nat.le_trans (x.property run) (Nat.le_max_left ..)
      · exact Nat.le_trans (y.property one tail run) (Nat.le_max_right ..)⟩

/-- Consecutive effects add. Only one arm can contribute at a selection. -/
def certify (pick : Select) : Nat → (steps : List IR.Step) → Check pick steps
  | 0, _ => .error "call bound depth"
  | _+1, [] => pure ⟨0, by intro p a ret env calls result h; cases h; simp [count]⟩
  | n+1, .bind .. :: rest => do
    let b ← certify pick n rest
    return ⟨b.val, by intro p a ret env calls result h; cases h with | bind _ tail => exact b.property tail⟩
  | n+1, .call c op _ _ :: rest => do
    let b ← certify pick n rest
    return ⟨(pick c op).toNat + b.val, by
      intro p a ret env calls result h
      cases h with
      | call _ tail =>
        have bound := b.property tail
        cases eq : pick c op <;> simp [count, eq] at bound ⊢ <;> omega⟩
  | n+1, .ask _ _ _ c op _ :: rest => do
    let b ← certify pick n rest
    return ⟨(pick c op).toNat + b.val, by
      intro p a ret env calls result h
      cases h with
      | ask _ _ tail =>
        have bound := b.property tail
        cases eq : pick c op <;> simp [count, eq] at bound ⊢ <;> omega⟩
  | n+1, .select _ _ _ _ arms :: rest => do
    let x ← alternatives pick (certify pick n) arms
    let y ← certify pick n rest
    return ⟨x.val + y.val, by
      intro p a ret env calls result h
      cases h with
      | select _ found first tail =>
        have b := Nat.add_le_add (x.property _ (List.mem_of_find?_eq_some found) first) (y.property tail)
        simpa [count] using b⟩
  | n+1, .fold _ _ _ _ _ _ _ _ body _ :: rest => do
    let x ← certify pick n body
    if zero : x.val = 0 then
      let y ← certify pick n rest
      return ⟨y.val, by
        intro p a ret env calls result h
        cases h with
        | fold _ _ _ loop tail =>
          have b := Nat.add_le_add (repeatZero (zero ▸ x.property : Bound pick body 0) loop) (y.property tail)
          simpa [count] using b⟩
    throw "selected calls may repeat inside a fold"

end Buttermilk.CallBound
