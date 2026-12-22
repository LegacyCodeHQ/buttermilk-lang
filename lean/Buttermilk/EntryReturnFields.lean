import Buttermilk.FieldRanges
import Buttermilk.MatchRun

/-!
# Exact choice returns in entry contracts

An entry can guarantee a choice with each named field copied from a
parameter. The check compares every reachable return with that complete
choice, including the source of each field.
-/

namespace Buttermilk.Verification.EntryReturnFields

open Source

structure Field where
  name : String
  input : String

structure Goal where
  tag : String
  fields : List Field

private def fieldsFor (f : FnDecl) : List PartDecl → List (Name × Value) → Option (List Field)
  | [], [] => some []
  | p :: ps, (name, .path input []) :: rest => do
    let param ← f.params.find? (·.name.text == input.text)
    guard (p.name.text == name.text && p.type.text == param.type.text && input.text != "result")
    let remaining ← fieldsFor f ps rest
    return ⟨name.text, input.text⟩ :: remaining
  | _, _ => none

def goalFor (file : File) (f : FnDecl) : Condition → Option Goal
  | .compare (.path result []) .eq (.tag tag fields) => do
    guard (result.text == "result")
    let choice ← choiceOf? file f.result.text tag.text
    return ⟨tag.text, ← fieldsFor f choice.parts fields⟩
  | _ => none

private def readFields (env : Env) : List Field → Option (List (String × Result))
  | [] => some []
  | field :: rest => do
    let value ← env.lookup field.input
    let values ← readFields env rest
    return (field.name, value) :: values

def Goal.expected (goal : Goal) (env : Env) : Option Result :=
  (readFields env goal.fields).map (.tag goal.tag)

def Goal.keeps (goal : Goal) (name : String) : Bool :=
  goal.fields.all fun field => field.input != name

private theorem readFields_bind {env : Env} {name : String} {value : Result} :
    ∀ {fields : List Field}, fields.all (fun field => field.input != name) = true →
      readFields ((name, value) :: env) fields = readFields env fields
  | [], _ => rfl
  | field :: rest, stays => by
    simp only [List.all_cons, Bool.and_eq_true, bne_iff_ne] at stays
    simp [readFields, List.lookup_cons, beq_eq_false_iff_ne.mpr stays.1, readFields_bind stays.2]

theorem Goal.expected_bind {goal : Goal} {env : Env} {name : String} {value : Result}
    (stays : goal.keeps name = true) :
    goal.expected ((name, value) :: env) = goal.expected env := by
  simp [Goal.expected, readFields_bind stays]

def Goal.ready (goal : Goal) (f : FnDecl) : Bool :=
  goal.fields.all fun field => (f.params.find? (·.name.text == field.input)).isSome

private theorem readFields_ready {file : File} {f : FnDecl} {args : List Result}
    (shapes : ShapeArgs file args f.params) :
    ∀ {fields : List Field}, fields.all (fun field =>
      (f.params.find? (·.name.text == field.input)).isSome) = true →
      (readFields (bindParams f.params args) fields).isSome = true
  | [], _ => rfl
  | field :: rest, ready => by
    simp only [List.all_cons, Bool.and_eq_true, Option.isSome_iff_exists] at ready
    obtain ⟨p, found⟩ := ready.1
    obtain ⟨value, seen, _⟩ := shapedParameter shapes found
    obtain ⟨values, known⟩ := Option.isSome_iff_exists.mp (readFields_ready shapes ready.2)
    simp [readFields, seen, known]

theorem Goal.expected_ready {file : File} {f : FnDecl} {args : List Result} {goal : Goal}
    (ready : goal.ready f = true) (shapes : ShapeArgs file args f.params) :
    (goal.expected (bindParams f.params args)).isSome = true := by
  simpa [Goal.expected] using readFields_ready shapes ready

private def copies (file : File) : List Field → List String → List (Name × Value) → Bool
  | [], _, [] => true
  | field :: rest, ty :: types, (name, .path input []) :: parts =>
    name.text == field.name && input.text == field.input &&
      (choiceOf? file ty input.text).isNone && copies file rest types parts
  | _, _, _ => false

def Goal.check (goal : Goal) (file : File) (ty : String) : Value → Bool
  | .tag tag fields => tag.text == goal.tag && copies file goal.fields (file.choicePartTypes ty tag.text) fields
  | _ => false

private theorem copies_sound {file answers depth env}
    {fields : List (Name × Value)} {types : List String} {calls results}
    (run : RunFields file answers depth env fields types calls results) {spec : List Field} {expected}
    (checked : copies file spec types fields = true)
    (read : readFields env spec = some expected) : results = expected := by
  unfold copies at checked
  split at checked <;> try contradiction
  · cases run
    simp_all [readFields]
  · rename_i field more ty nextTypes name head rest _ _ _
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at checked
    obtain ⟨⟨⟨fieldName, inputName⟩, noChoice⟩, remaining⟩ := checked
    cases run with
    | cons first tail =>
      obtain ⟨input, found, payload⟩ := Option.bind_eq_some_iff.mp read
      obtain ⟨values, readMore, same⟩ := Option.bind_eq_some_iff.mp payload
      have copied := copies_sound tail remaining readMore
      cases first with
      | tagAlone known => rw [known] at noChoice; contradiction
      | path _ lookup projected =>
        cases lookup with
        | «local» seen =>
          rw [inputName, found] at seen
          simp [Result.project] at projected
          cases seen
          simpa [fieldName, projected, copied] using same
        | «global» missing _ _ => rw [inputName, found] at missing; contradiction
termination_by fields.length

theorem Goal.check_sound {goal : Goal} {file ty value answers depth env calls r expected}
    (checked : goal.check file ty value = true)
    (read : goal.expected env = some expected)
    (run : RunValue file answers depth env value ty calls r) : r = expected := by
  unfold Goal.check at checked
  split at checked <;> try contradiction
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨parts, known, same⟩ := Option.map_eq_some_iff.mp read
  cases run with
  | tag actual =>
    have copied := copies_sound actual checked.2 known
    simp [checked.1, copied, same]

end Buttermilk.Verification.EntryReturnFields
