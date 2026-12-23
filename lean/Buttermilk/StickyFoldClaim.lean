import Buttermilk.Claims

/-!
# A kept tag, proved against the source semantics

`claimOutcome_sound` covers a K9 claim for the evaluation the checks reason about.
This theorem covers it for the source semantics: when K9 accepts a claim, it holds
for every run of the function on arguments of its parameters' shapes, whatever the
number of items.
-/

namespace Buttermilk.Verification

open Buttermilk.Source

/-- Where K9 accepts a claim of `f`, the claim holds for every result of a run. -/
theorem keptFold_claim_sound {file : File} {f : FnDecl} {c : Claim}
    (single : c.each = none) (k : keptFold? file f c = true) {args : List Result} (shapes : ShapeArgs file args f.params)
    {answers : List Answer} {depth : Nat} {calls : List Call} {r : Result}
    (shape : HasShape file r f.result.text)
    (run : RunBody file answers depth (bindParams f.params args) f.steps f.returnValue f.result.text calls r) :
    claimTrue file f (("result", r) :: bindParams f.params args) c = true := by
  simp only [claimTrue, single]
  refine keptFold_claim_holds k shapes shape ?_
  intro _ _ _ _ _ _ _ _ returned steps bound startFree accFree tagSome bodySteps bodyKeeps
  rw [steps, returned] at run
  cases run with
  | ret value =>
    cases value with
    | forValue _ _ _ _ initial folded =>
      exact fold_keeps accFree tagSome bodySteps bodyKeeps folded (by
        cases initial with
        | tagAlone found => simp [found] at startFree
        | path _ read projected =>
          cases read with
          | «local» found =>
            rw [bound] at found; cases found
            simp only [Result.project, Option.some.injEq] at projected
            exact projected.symm
          | global missing _ _ => rw [bound] at missing; contradiction)

end Buttermilk.Verification
