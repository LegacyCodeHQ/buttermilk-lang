import Buttermilk.RelationalGuards

/-! Locate a projection in a value that constructs some fields and copies others. -/

namespace Buttermilk.Verification.ProjectedValue

open RelationalGuards (Path fieldSite fieldSite_sound)

structure Site where
  value : Value
  type : String
  remaining : List Name

/-- Follow written fields until the value is returned whole or copied from
somewhere else. The remainder is a projection on that value. -/
def site (file : File) : List Name → String → Value → Option Site
  | [], type, value => some ⟨value, type, []⟩
  | field :: fields, type, .parts written _ => do
    let (child, childType) ← fieldSite field written (file.partTypes type)
    site file fields childType child
  | fields, type, value => some ⟨value, type, fields⟩

theorem site_sound {file : File} {env : List (String × Result)} {result : Result} :
    ∀ {fields : List Name} {type : String} {value : Value} {target : Site},
      site file fields type value = some target →
      SourceEvaluates file true env value type result →
      ∃ part, SourceEvaluates file true env target.value target.type part ∧
        result.project fields = part.project target.remaining := by
  intro fields
  induction fields generalizing result with
  | nil =>
    intro type value target found run
    simp [site] at found
    cases found
    exact ⟨result, run, rfl⟩
  | cons field fields ih =>
    intro type value target found run
    unfold site at found
    split at found
    · contradiction
    · rename_i aligned
      obtain ⟨rfl, rfl⟩ := List.cons.inj aligned
      simp only [Option.bind_eq_bind] at found
      obtain ⟨⟨child, ty⟩, present, next⟩ := Option.bind_eq_some_iff.mp found
      cases run with
      | parts stored =>
        obtain ⟨part, read, evaluated⟩ := fieldSite_sound stored present
        obtain ⟨endValue, endRun, projected⟩ := ih next evaluated
        exact ⟨endValue, endRun, by simp [Result.project, read, projected]⟩
    ·
      cases found
      exact ⟨result, run, rfl⟩

/-- A projected field may be copied from a known path even when the
surrounding record was built by the return expression. -/
def copiedPath (file : File) (type : String) (value : Value) (fields : List Name) : Option Path := do
  let found ← site file fields type value
  match found.value with
  | .path root parts =>
    if parts.isEmpty && (choiceOf? file found.type root.text).isSome then none
    else some ⟨root.text, (parts ++ found.remaining).map Name.text⟩
  | _ => none

private theorem evaluatedPath {file : File} {env : List (String × Result)}
    {type : String} {head : Name} {parts : List Name} {result : Result}
    (notTag : parts = [] → choiceOf? file type head.text = none)
    (localName : (env.lookup head.text).isSome = true)
    (run : SourceEvaluates file true env (.path head parts) type result) :
    ∃ base, env.lookup head.text = some base ∧ base.project parts = some result := by
  cases run with
  | tagAlone tag => rw [notTag rfl] at tag; contradiction
  | param _ lookup projected _ => exact ⟨_, lookup, projected⟩
  | value _ missing _ _ _ _ => simp [missing] at localName

theorem copiedPath_sound {file : File} {env : List (String × Result)}
    {type : String} {value : Value} {fields : List Name} {path : Path} {result : Result}
    (found : copiedPath file type value fields = some path)
    (localName : (env.lookup path.root).isSome = true)
    (run : SourceEvaluates file true env value type result) :
    result.project fields = path.read env := by
  unfold copiedPath at found
  simp only [Option.bind_eq_bind] at found
  obtain ⟨target, located, found⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨part, evaluated, projected⟩ := site_sound located run
  split at found
  next head parts matched =>
    split at found
    · contradiction
    · rename_i plain
      cases found
      rw [matched] at evaluated
      have notTag (bare : parts = []) : choiceOf? file target.type head.text = none := by
        simp [bare] at plain
        exact plain
      obtain ⟨base, bound, read⟩ := evaluatedPath notTag localName evaluated
      rw [projected, Path.read]
      simp only [bound, Option.bind_some]
      have normalized : base.project (Path.names (⟨head.text, (parts ++ target.remaining).map Name.text⟩ : Path)) =
          base.project (parts ++ target.remaining) := projectNames (by simp [Path.names, Function.comp_def])
      rw [normalized, RelationalGuards.project_append _ read]
  next => contradiction

end Buttermilk.Verification.ProjectedValue
