import Buttermilk.RustIntAddition
import Buttermilk.TypeScriptIntAddition

namespace Buttermilk

def int32Sub (a b : Int) := (Int32.ofInt a - Int32.ofInt b).toInt

def WrappingSub (a b r : Int) : Prop :=
  InSignedInt r ∧ (r - (a - b)) % 4294967296 = 0

theorem wrappingSub_iff {a b r : Int} : WrappingSub a b r ↔ r = int32Sub a b := by
  have word : int32Sub a b = int32Add a (-b) := by
    unfold int32Sub int32Add
    rw [← Int32.ofInt_sub, ← Int32.ofInt_add, Int.sub_eq_add_neg]
  rw [word, ← RustIntAddition.rust_wrapping_add_iff]
  simp only [WrappingSub, RustIntAddition.WrappingAdds, Int.sub_eq_add_neg]

open TypeScriptIntAddition

def NumberSub (a b r : Int) : Prop :=
  NumberRepresents a ∧ NumberRepresents b ∧ NumberRepresents r ∧
    ∀ candidate, NumberRepresents candidate →
      (r - (a - b)).natAbs ≤ (candidate - (a - b)).natAbs

theorem numberSub_iff {a b r : Int} (ha : InSignedInt a) (hb : InSignedInt b)
    (hd : InSignedInt (a - b)) : NumberSub a b r ↔ r = a - b := by
  constructor
  · rintro ⟨_, _, _, nearest⟩
    have h := nearest _ (number_represents_int hd)
    simp at h
    omega
  · rintro rfl
    exact ⟨number_represents_int ha, number_represents_int hb, number_represents_int hd,
      fun _ _ => by simp⟩

theorem primitive_sub_preserved {p : IR.Program} {env : List (String × Result)}
    {type : String} {left right : IR.Expr} {a b r : Int}
    (narrow : p.isLong type = false) (ha : InSignedInt a) (hb : InSignedInt b)
    (hd : InSignedInt (a - b)) (lhs : IR.EvalIR p env left (.number a))
    (rhs : IR.EvalIR p env right (.number b)) :
    let ir := IR.EvalIR p env (.call type .minus .primitive left right) (.number r)
    (ir ↔ r = int32Sub a b) ∧ (ir ↔ WrappingSub a b r) ∧ (ir ↔ NumberSub a b r) := by
  have ev := IR.EvalIR.primitive (type := type) (op := .minus) lhs rhs rfl
  rw [narrow] at ev
  change IR.EvalIR p env (.call type .minus .primitive left right) (.number (a - b)) at ev
  have exactWord : int32Sub a b = a - b := by
    unfold int32Sub
    rw [← Int32.ofInt_sub, int32_represents_int hd]
  dsimp only
  rw [wrappingSub_iff, exactWord, numberSub_iff ha hb hd]
  have same : IR.EvalIR p env (.call type .minus .primitive left right) (.number r) ↔
      r = a - b := ⟨fun h => Result.number.inj (IR.evalIR_det h ev), by rintro rfl; exact ev⟩
  exact ⟨same, same, same⟩

end Buttermilk
