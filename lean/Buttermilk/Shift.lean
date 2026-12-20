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

def ShiftModels (wide : Bool) (scope : ShiftScope) (env : Env) (x : Int) : Prop :=
  ∀ n k, scope.lookup n = some (some k) → env.lookup n = some (.number (wrapInteger wide (x + k)))

theorem ShiftModels.bind {wide : Bool} {scope : ShiftScope} {env : Env} {x : Int}
    (h : ShiftModels wide scope env x) (name : String) {delta : Option Int} {r : Result}
    (value : ∀ k, delta = some k → r = .number (wrapInteger wide (x + k))) :
    ShiftModels wide ((name, delta) :: scope) ((name, r) :: env) x := by
  intro n k known
  by_cases same : n = name
  · subst n
    simp at known ⊢
    exact value k known
  · have different : (n == name) = false := by simpa using same
    simpa only [List.lookup_cons, different] using
      h n k (by simpa only [List.lookup_cons, different] using known)

/-- Recognize a return expression that shifts its input by a fixed integer. -/
def shift (file : File) (wide : Bool) (ty : String) (scope : ShiftScope) : Value → Option Int
  | .path n [] =>
    if (choiceOf? file ty n.text).isNone then (scope.lookup n.text).join else none
  | .binary op left (.number text _) =>
    if (op.op == .plus || op.op == .minus) && (file.definedOp? ty op.op).isNone &&
        file.isLong ty == wide then
      (shift file wide ty scope left).map fun k =>
        if op.op == .plus then k + text.toInt! else k - text.toInt!
    else none
  | _ => none

theorem shift_sound {withMatch : Bool} {file : File} {wide : Bool} {ty : String} {scope : ShiftScope} {env : Env}
    (v : Value) {x k : Int} {r : Result} (model : ShiftModels wide scope env x)
    (hs : shift file wide ty scope v = some k) (he : SourceEvaluates file withMatch env v ty r) : r = .number (wrapInteger wide (x + k)) := by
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
      | param _ lookup project _ =>
        rw [actual] at lookup
        cases lookup
        simpa [Result.project] using project.symm
      | value _ lookup _ _ _ _ => rw [actual] at lookup; contradiction
  case binary op left right =>
    cases right <;> try (dsimp at hs) <;> try contradiction
    case number text pos =>
      try (dsimp at hs)
      split at hs <;> try contradiction
      rename_i hop
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hop
      obtain ⟨⟨operator, primitive⟩, storage⟩ := hop
      cases hk : shift file wide ty scope left with
      | none => simp [hk] at hs
      | some delta =>
        simp [hk] at hs
        subst k
        cases he with
        | defined h _ _ _ => rw [primitive] at h; contradiction
        | primitive _ _ hl hr | unwrapped _ _ _ _ hl hr =>
          have hl' := shift_sound left model hk hl
          cases hl'
          cases hr
          rcases operator with ho | ho
          · have assoc : x + delta + text.toInt! = x + (delta + text.toInt!) := by omega
            rw [ho, storage]
            simp only [Op.arithmetic, wrapInteger, ho, beq_self_eq_true, ↓reduceIte]
            cases wide <;> simp [assoc]
          · have assoc : x + delta - text.toInt! = x + (delta - text.toInt!) := by omega
            rw [ho, storage]
            simp only [Op.arithmetic, wrapInteger, ho, reduceCtorEq, ↓reduceIte]
            cases wide <;> simp [assoc]
termination_by v

/-- Carry offsets through sequential local bindings before inspecting the return. -/
def bodyShift (file : File) (wide : Bool) (ty : String) (ret : Value) : ShiftScope → List Step → Option Int
  | scope, [] => shift file wide ty scope ret
  | scope, .bind name t v :: rest =>
    bodyShift file wide ty ret ((name.text, shift file wide t.text scope v) :: scope) rest
  | _, _ => none

theorem bodyShift_sound {withMatch wide : Bool} {file : File} {ty : String} {ret : Value}
    {scope : ShiftScope} {env : Env} {steps : List Step} {x k : Int} {r : Result}
    (model : ShiftModels wide scope env x) (checked : bodyShift file wide ty ret scope steps = some k)
    (eval : SourceEvaluatesBody file withMatch env steps ret ty r) : r = .number (wrapInteger wide (x + k)) := by
  induction steps generalizing scope env with
  | nil =>
    cases eval with
    | ret e => exact shift_sound ret model checked e
  | cons step rest ih =>
    cases eval with
    | bind value body =>
      exact ih (model.bind _ (fun _ hv => shift_sound _ model hv value)) checked body

end Buttermilk.Verification
