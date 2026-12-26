import Buttermilk.ProjectedValue
import Buttermilk.CompatibilityScan

/-! Certify the exact payload of a direct append within a returned record. -/

namespace Buttermilk.Verification.ProjectedAppend

open RelationalGuards (Path pathOf read_evaluated_path)
open ProjectedValue (site)

def checks (file : File) (type : String) (value : Value) (parts : List Name) (input payload : Path) : Bool :=
  (site file parts type value).any fun target =>
    target.remaining.isEmpty &&
    match target.value with
    | .listAppend source (.path root suffix) _ receiver =>
      decide (pathOf source = some input) && decide (pathOf (.path root suffix) = some payload) &&
        (file.listItem? receiver).any (fun item => (choiceOf? file item root.text).isNone)
    | _ => false

theorem checks_sound {file : File} {type : String} {value : Value} {parts : List Name} {input payload : Path}
    {env : List (String × Result)} {rows : List Result} {row result : Result}
    (checked : checks file type value parts input payload = true)
    (prior : input.read env = some (.list rows)) (selected : payload.read env = some row)
    (run : SourceEvaluates file true env value type result) :
    result.project parts = some (.list (appendItem rows row)) := by
  obtain ⟨target, found, checked⟩ := (Option.any_eq_true ..).mp checked
  simp only [Bool.and_eq_true, List.isEmpty_iff] at checked
  obtain ⟨empty, append⟩ := checked
  obtain ⟨r, evaluated, projected⟩ := ProjectedValue.site_sound found run
  rw [empty, Result.project] at projected
  split at append
  next source root suffix method receiver expression =>
    rw [expression] at evaluated
    simp only [Bool.and_eq_true, decide_eq_true_eq, pathOf, Option.some.injEq] at append
    obtain ⟨⟨inputPath, payloadPath⟩, listed⟩ := append
    subst payload
    obtain ⟨item, itemType, plainRow⟩ := (Option.any_eq_true ..).mp listed
    have nonTag := Option.isNone_iff_eq_none.mp plainRow
    cases path : source <;> simp [path, pathOf] at inputPath
    case path head names =>
      subst input
      rw [path] at evaluated
      cases evaluated with
      | listAppend declared old added _ =>
        rw [itemType] at declared
        cases declared
        have actualRows := read_evaluated_path (suffix := [])
          (CompatibilityScan.list_no_choice itemType _) (by simpa using prior) old
        have actualRow := read_evaluated_path (suffix := []) nonTag (by simpa using selected) added
        simp only [Result.project, Option.some.injEq, Result.list.injEq] at actualRows actualRow
        simpa [actualRows, actualRow] using projected
  next => contradiction

end Buttermilk.Verification.ProjectedAppend
