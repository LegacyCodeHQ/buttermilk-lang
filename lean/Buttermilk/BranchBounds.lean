import Buttermilk.Bounds

namespace Buttermilk.Verification

/-- Intersect the previous interval with the condition that selected this branch. -/
private def narrow (bounds : Bounds) (op : Op) (taken : Bool) (limit : Int) : Bounds :=
  match op, taken with
  | .less, true | .greaterEqual, false => ⟨bounds.lo, min bounds.hi (limit - 1)⟩
  | .lessEqual, true | .greater, false => ⟨bounds.lo, min bounds.hi limit⟩
  | .greater, true | .lessEqual, false => ⟨max bounds.lo (limit + 1), bounds.hi⟩
  | .greaterEqual, true | .less, false => ⟨max bounds.lo limit, bounds.hi⟩
  | _, _ => bounds

private theorem narrow_contains {bounds : Bounds} {op : Op} {taken : Bool} {limit x : Int}
    (lo : bounds.lo ≤ x) (hi : x ≤ bounds.hi)
    (decision : op.test (.number x) (.number limit) = taken) :
    (narrow bounds op taken limit).contains (.number x) := by
  refine ⟨x, rfl, ?_, ?_⟩ <;>
    cases op <;> cases taken <;> simp [narrow, Op.test] at decision ⊢ <;> omega

private def reversed : Op → Op
  | .less => .greater
  | .lessEqual => .greaterEqual
  | .greater => .less
  | .greaterEqual => .lessEqual
  | op => op

private theorem reversed_ordering (op : Op) : (reversed op).isOrdering = op.isOrdering := by
  cases op <;> rfl

private theorem reversed_test {op : Op} (ordered : op.isOrdering = true) (a b : Result) :
    (reversed op).test b a = op.test a b := by
  cases op <;> simp [Op.isOrdering] at ordered <;> cases a <;> cases b <;> rfl

private def refineName (file : File) (scope : Scope) (name : Name) (type : String)
    (op : Op) (taken : Bool) (digits : String) : Scope :=
  if op.isOrdering && intBacked file type then
    match (scope.lookup name.text).join with
    | some bounds => (name.text, some (narrow bounds op taken digits.toInt!)) :: scope
    | none => scope
  else scope

/-- Keep evidence local to a branch. The other endpoint comes from an existing
interval, so an unknown local never gains a fabricated integer range. -/
def refineBranch (file : File) (scope : Scope) (type : String) (op : Op) (taken : Bool)
    (left right : Value) : Scope :=
  match left, right with
  | .path name [], .number digits _ => refineName file scope name type op taken digits
  | .number digits _, .path name [] => refineName file scope name type (reversed op) taken digits
  | _, _ => scope

private theorem integer_has_no_choice {file : File} {type : String}
    (numeric : intBacked file type = true) (name : String) : choiceOf? file type name = none := by
  unfold intBacked at numeric
  unfold choiceOf?
  split at numeric <;> simp_all

private theorem refineName_sound {file : File} {scope : Scope} {env : Env} {name : Name}
    {type : String} {op : Op} {taken : Bool} {digits : String} {position : Position}
    {withMatch : Bool} {a b : Result} (models : Models scope env)
    (named : SourceEvaluates file withMatch env (.path name []) type a)
    (literal : SourceEvaluates file withMatch env (.number digits position) type b)
    (decision : op.test a b = taken) :
    Models (refineName file scope name type op taken digits) env := by
  unfold refineName
  split
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    have numeric := ok.2
    cases lookup : scope.lookup name.text with
    | none => simpa [lookup] using models
    | some entry =>
      cases entry with
      | none => simpa [lookup] using models
      | some bounds =>
        have model := models name.text
        simp only [Models, lookup] at model
        obtain ⟨value, runtime, x, rfl, lo, hi⟩ := model
        have evaluated : a = .number x := by
          cases named with
          | tagAlone tag => rw [integer_has_no_choice numeric] at tag; contradiction
          | param _ found project _ =>
            rw [runtime] at found
            cases found
            simpa [Result.project] using project.symm
          | value _ missing _ _ _ _ => rw [runtime] at missing; contradiction
        cases literal
        simp only [lookup, Option.join_some]
        intro key
        by_cases same : key = name.text
        · subst key
          simpa using Exists.intro (.number x) ⟨runtime, narrow_contains lo hi (evaluated ▸ decision)⟩
        · have different : (key == name.text) = false := by simpa using same
          simpa [List.lookup_cons, different] using models key
  · exact models

/-- Evaluating a condition and taking a branch establishes its refined scope. -/
theorem refineBranch_sound {file : File} {scope : Scope} {env : Env} {type : String}
    {op : Op} {taken : Bool} {left right : Value} {withMatch : Bool} {a b : Result}
    (models : Models scope env) (first : SourceEvaluates file withMatch env left type a)
    (second : SourceEvaluates file withMatch env right type b) (decision : op.test a b = taken) :
    Models (refineBranch file scope type op taken left right) env := by
  unfold refineBranch
  split
  · exact refineName_sound models first second decision
  · by_cases ordered : op.isOrdering = true
    · exact refineName_sound models second first ((reversed_test ordered a b).trans decision)
    · have noOrder : op.isOrdering = false := by simpa using ordered
      simpa [refineName, reversed_ordering, noOrder] using models
  · exact models

end Buttermilk.Verification
