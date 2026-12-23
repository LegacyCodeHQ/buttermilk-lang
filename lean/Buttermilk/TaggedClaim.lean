import Buttermilk.FieldPostcondition

namespace Buttermilk.Verification

/-- A payload equality selected by a result tag. -/
structure TaggedRule where
  tag : Name
  field : Name
  rest : List Name
  rhs : Name

def taggedRule? (f : FnDecl) (c : Claim) : Option TaggedRule :=
  match c.given, c.holds with
  | some (.compare (.path x []) .eq (.path tag [])),
      .compare (.path y (field :: rest)) .eq (.path rhs []) =>
    if x.text == "result" && y.text == "result" &&
        !f.params.any (·.name.text == tag.text) then some ⟨tag, field, rest, rhs⟩ else none
  | _, _ => none

namespace TaggedRule

def valid (q : TaggedRule) (file : File) (f : FnDecl) : Bool := Id.run do
  if q.rhs.text == "result" || q.tag.text == "result" then return false
  let some choice := choiceOf? file f.result.text q.tag.text | return false
  let some field := choice.parts.find? (·.name.text == q.field.text) | return false
  let some ty := followParts file field.type.text q.rest | return false
  match f.params.find? (·.name.text == q.rhs.text) with
  | some p => return p.type.text == ty && (choiceOf? file ty q.rhs.text).isNone
  | none => return (choiceOf? file ty q.rhs.text).any (·.parts.isEmpty)

/-- Only the selected tag owes a payload. Its value must equal the original
parameter, or the named nullary choice when the name is not a parameter. -/
def holds (q : TaggedRule) (env : Env) (r : Result) : Bool :=
  match r with
  | .tag tag _ =>
    if tag == q.tag.text then
      decide (r.project (q.field :: q.rest) = some ((env.lookup q.rhs.text).getD (.tag q.rhs.text [])))
    else true
  | _ => false

private def selectField (name : String) : List (Name × Value) → List String → Option (Value × String)
  | (n, v) :: fs, t :: ts => if name == n.text then some (v, t) else selectField name fs ts
  | _, _ => none

private theorem selectField_sound {file : File} {env : Env} {fs ts rs} {name ty : String} {v : Value}
    (found : selectField name fs ts = some (v, ty))
    (ev : SourceEvaluatesFields file true env fs ts rs) :
    ∃ r, rs.lookup name = some r ∧ SourceEvaluates file true env v ty r := by
  cases ev with
  | nil => contradiction
  | cons head tail =>
    simp only [selectField] at found
    split at found
    · cases found
      exact ⟨_, by simp [List.lookup_cons, *], head⟩
    · obtain ⟨_, h, e⟩ := selectField_sound found tail
      exact ⟨_, by simp [List.lookup_cons, *], e⟩
termination_by fs.length

private def copies (file : File) (rhs : String) (param : Bool) :
    List Name → Value → String → Bool
  | [], .path n [], ty => n.text == rhs && (choiceOf? file ty n.text).isNone == param
  | part :: rest, .parts fs _, ty =>
    (selectField part.text fs (file.partTypes ty)).any fun (v, t) => copies file rhs param rest v t
  | _, _, _ => false

private theorem copies_sound {file : File} {env : Env} {rhs ty : String} {v : Value} {r : Result}
    {path : List Name}
    (ok : copies file rhs (env.lookup rhs).isSome path v ty = true)
    (ev : SourceEvaluates file true env v ty r) :
    r.project path = some ((env.lookup rhs).getD (.tag rhs [])) := by
  induction path generalizing v ty r with
  | nil =>
    unfold copies at ok
    split at ok <;> try contradiction
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨same, h⟩ := ok
    cases ev with
    | tagAlone tag =>
      rw [tag] at h
      cases e : env.lookup rhs <;> simp_all [Result.project]
    | param noTag lookup proj _ =>
      rw [← same, lookup]
      simpa [Result.project] using proj.symm
    | value noTag missing _ _ _ _ =>
      rw [noTag rfl, ← same, missing] at h
      contradiction
  | cons part rest ih =>
    cases v <;> try contradiction
    case parts fs pos =>
      simp only [copies] at ok
      cases e : selectField part.text fs (file.partTypes ty) with
      | none => simp [e] at ok
      | some pair =>
        obtain ⟨v,t⟩ := pair
        simp only [e, Option.any] at ok
        cases ev with
        | parts fields =>
          obtain ⟨_, found, evaluated⟩ := selectField_sound e fields
          simpa [Result.project, found] using ih ok evaluated

private def safe (rhs : String) : Step → Bool
  | .bind name _ _ => rhs != name.text
  | _ => false

private theorem scope {file : File} {env : Env} {steps : List Step} {rhs ty : String}
    {v : Value} {r : Result} (ok : steps.all (safe rhs) = true)
    (ev : SourceEvaluatesBody file true env steps v ty r) :
    ∃ finalEnv : Env, SourceEvaluates file true finalEnv v ty r ∧
      finalEnv.lookup rhs = env.lookup rhs := by
  cases ev with
  | ret e => exact ⟨_, e, rfl⟩
  | bind _ tail =>
    simp only [List.all_cons, Bool.and_eq_true, safe, bne_iff_ne] at ok
    obtain ⟨_, e, h⟩ := scope ok.2 tail
    exact ⟨_, e, by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr ok.1] using h⟩
termination_by steps.length

/-- Check every explicit constructor selected by the guard. -/
private def check (q : TaggedRule) (file : File) (ty : String) (param : Bool) :
    Nat → List Step → Value → Bool
  | 0, _, _ => false
  | fuel + 1, steps, v =>
    steps.all (safe q.rhs.text) &&
    match v with
    | .tag tag fields =>
      tag.text != q.tag.text ||
        (selectField q.field.text fields (file.choicePartTypes ty tag.text)).any fun (value, t) =>
          copies file q.rhs.text param q.rest value t
    | .path name [] => name.text != q.tag.text && (choiceOf? file ty name.text).isSome
    | .matchValue _ _ arms _ =>
      arms.all fun a => check q file ty param fuel (a.steps.getD []) a.result
    | .ifValue _ _ _ _ yes no _ =>
      check q file ty param fuel (yes.steps.getD []) yes.result &&
      check q file ty param fuel (no.steps.getD []) no.result
    | _ => false

private theorem check_sound {q : TaggedRule} {file : File} {env : Env} {ty : String}
    {steps : List Step} {v : Value} {r : Result} {fuel : Nat}
    (ok : q.check file ty (env.lookup q.rhs.text).isSome fuel steps v = true)
    (ev : SourceEvaluatesBody file true env steps v ty r) : q.holds env r = true := by
  induction fuel generalizing env steps v r with
  | zero => contradiction
  | succ fuel ih =>
    simp only [check, Bool.and_eq_true] at ok
    obtain ⟨scopeEnv, evaluated, same⟩ := scope ok.1 ev
    have passed := ok.2
    rw [← same] at passed
    suffices q.holds scopeEnv r = true by simpa [holds, same] using this
    clear ev ok
    cases evaluated with
    | @tag _ name fs _ results fields =>
      simp only [Bool.or_eq_true, bne_iff_ne] at passed
      simp only [holds]
      split
      · rename_i equal
        have selected := passed.resolve_left (fun h => h (beq_iff_eq.mp equal))
        cases e : selectField q.field.text fs (file.choicePartTypes ty name.text) with
        | none => simp [e] at selected
        | some pair =>
          obtain ⟨v,t⟩ := pair
          simp only [e, Option.any] at selected
          obtain ⟨_, found, value⟩ := selectField_sound e fields
          simp only [decide_eq_true_eq]
          simpa [Result.project, found] using copies_sound selected value
      · rfl
    | tagAlone tag =>
      simp only [Bool.and_eq_true, bne_iff_ne] at passed
      simp [holds, beq_eq_false_iff_ne.mpr passed.1]
    | param parts _ _ _ =>
      split at passed <;> try contradiction
      rename_i eq
      cases eq
      simp [parts rfl] at passed
    | value parts _ _ _ _ _ =>
      split at passed <;> try contradiction
      rename_i eq
      cases eq
      simp [parts rfl] at passed
    | matchLocal _ _ found branch =>
      exact ih (List.all_eq_true.mp passed _ (List.mem_of_find?_eq_some found)) branch
    | matchGlobal _ _ _ _ found branch =>
      exact ih (List.all_eq_true.mp passed _ (List.mem_of_find?_eq_some found)) branch
    | ifValue _ _ _ branch =>
      simp only [Bool.and_eq_true] at passed
      dsimp only at branch
      split at branch
      · exact ih passed.1 branch
      · exact ih passed.2 branch
    | _ => contradiction

private theorem boundParameter {file : File} {args : List Result} {params : List ParamDecl}
    (shapes : ShapeArgs file args params) (name : String) :
    ((bindParams params args).lookup name).isSome = params.any (fun p => name == p.name.text) := by
  induction shapes with
  | nil => rfl
  | cons _ _ ih =>
    simp only [bindParams, List.lookup_cons, List.any_cons]
    split <;> simp_all

def proves (q : TaggedRule) (file : File) (f : FnDecl) (fuel : Nat) : Bool :=
  q.check file f.result.text (f.params.any (fun p => q.rhs.text == p.name.text))
    fuel f.steps f.returnValue

theorem proves_sound {q : TaggedRule} {file : File} {f : FnDecl} {fuel : Nat}
    {args : List Result} {r : Result}
    (ok : q.proves file f fuel = true) (shapes : ShapeArgs file args f.params)
    (ev : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    q.holds (bindParams f.params args) r = true := by
  unfold proves at ok
  rw [← boundParameter shapes] at ok
  exact check_sound ok ev

end TaggedRule
end Buttermilk.Verification
