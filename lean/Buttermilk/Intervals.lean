import Buttermilk.IR

namespace Buttermilk.Intervals
open IR

/-- A constant result throughout a half-open interval of the final input. -/
def certify (p : Program) (f : IR.Function) (args : List Result) (lo hi : Nat)
    (expected : Result) : Except String { _u : Unit // ∀ i : Nat, lo ≤ i → i < hi →
      EvalBodyIR p (bindNames f.params (args ++ [.number i])) f.steps f.returnValue expected } := do
  let test := fun i : Nat => evalBodyIR p 256 (bindNames f.params (args ++ [.number i]))
    f.steps f.returnValue
  if h : (List.range (hi - lo)).all (fun i => test (lo + i) == some expected) = true then
    return ⟨(), fun i low high => by
      have mem : i - lo ∈ List.range (hi - lo) := List.mem_range.mpr (by omega)
      have ok : test (lo + (i - lo)) = some expected := eq_of_beq (List.all_eq_true.mp h _ mem)
      rw [Nat.add_sub_of_le low] at ok
      exact evalBodyIR_sound p 256 _ _ _ _ ok⟩
  throw s!"{f.name}: unexpected result in [{lo}, {hi})"

end Buttermilk.Intervals
