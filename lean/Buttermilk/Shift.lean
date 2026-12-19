import Buttermilk.Estimate

namespace Buttermilk.Verification

/-- Compare a result with the original input by comparing their difference
with the clause's mathematical bound. -/
def relativeTarget (c : Predicate) : Predicate :=
  { c with literal := "0", parameter := none }

def HoldsFor (c : Predicate) (input result : Int) : Prop :=
  if c.parameter.isSome then Holds (relativeTarget c) (result - input) else Holds c result

/-- Known local values equal the original input plus a fixed offset. -/
abbrev ShiftScope := List (String × Option Int)

def ShiftModels (scope : ShiftScope) (env : Env) (x : Int) : Prop :=
  ∀ n k, scope.lookup n = some (some k) → env.lookup n = some (.number (x + k))

theorem ShiftModels.bind {scope : ShiftScope} {env : Env} {x : Int}
    (h : ShiftModels scope env x) (name : String) {delta : Option Int} {r : Result}
    (value : ∀ k, delta = some k → r = .number (x + k)) :
    ShiftModels ((name, delta) :: scope) ((name, r) :: env) x := by
  intro n k known
  by_cases same : n = name
  · subst n
    simp at known ⊢
    exact value k known
  · have different : (n == name) = false := by simpa using same
    simpa only [List.lookup_cons, different] using
      h n k (by simpa only [List.lookup_cons, different] using known)

/-- Recognize a return expression that shifts its input by a fixed integer. -/
def shift (file : File) (ty : String) (scope : ShiftScope) : Value → Option Int
  | .path n [] =>
    if (choiceOf? file ty n.text).isNone then (scope.lookup n.text).join else none
  | .binary op left (.number text _) =>
    if op.op == .minus && (file.definedOp? ty op.op).isNone then
      (shift file ty scope left).map (· - text.toInt!)
    else none
  | _ => none

theorem shift_sound {withMatch : Bool} {file : File} {ty : String} {scope : ShiftScope} {env : Env}
    (v : Value) {x k : Int} {r : Result} (model : ShiftModels scope env x)
    (hs : shift file ty scope v = some k) (he : SourceEvaluates file withMatch env v ty r) : r = .number (x + k) := by
  cases v <;> rw [shift.eq_def] at hs <;> try (dsimp at hs) <;> try contradiction
  case path n parts =>
    cases parts with
    | cons => contradiction
    | nil =>
      try (dsimp at hs)
      split at hs <;> try contradiction
      rename_i h
      have noTag := Option.isNone_iff_eq_none.mp h
      have known : scope.lookup n.text = some (some k) := by
        cases hlookup : scope.lookup n.text <;> simp_all
      have actual := model n.text k known
      cases he with
      | tagAlone tag => rw [noTag] at tag; contradiction
      | param _ lookup project =>
        rw [actual] at lookup
        cases lookup
        simpa [Result.project] using project.symm
      | value _ lookup _ _ _ => rw [actual] at lookup; contradiction
  case binary op left right =>
    cases right <;> try (dsimp at hs) <;> try contradiction
    case number text pos =>
      try (dsimp at hs)
      split at hs <;> try contradiction
      rename_i hop
      simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hop
      cases hk : shift file ty scope left with
      | none => simp [hk] at hs
      | some delta =>
        simp [hk] at hs
        subst k
        cases he with
        | defined h _ _ _ => rw [hop.2] at h; contradiction
        | primitive _ _ hl hr =>
          have hl' := shift_sound left model hk hl
          cases hl'
          cases hr
          simp [hop.1]
          omega
termination_by v

/-- Carry offsets through sequential local bindings before inspecting the return. -/
def bodyShift (file : File) (ty : String) (ret : Value) : ShiftScope → List Step → Option Int
  | scope, [] => shift file ty scope ret
  | scope, .bind name t v :: rest =>
    bodyShift file ty ret ((name.text, shift file t.text scope v) :: scope) rest
  | _, _ => none

theorem bodyShift_sound {withMatch : Bool} {file : File} {ty : String} {ret : Value}
    {scope : ShiftScope} {env : Env} {steps : List Step} {x k : Int} {r : Result}
    (model : ShiftModels scope env x) (checked : bodyShift file ty ret scope steps = some k)
    (eval : SourceEvaluatesBody file withMatch env steps ret ty r) : r = .number (x + k) := by
  induction steps generalizing scope env with
  | nil =>
    cases eval with
    | ret e => exact shift_sound ret model checked e
  | cons step rest ih =>
    cases eval with
    | bind value body =>
      exact ih (model.bind _ (fun _ hv => shift_sound _ model hv value)) checked body

end Buttermilk.Verification
