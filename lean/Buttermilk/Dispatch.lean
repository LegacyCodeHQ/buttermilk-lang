import Buttermilk.IR

namespace Buttermilk.IR

variable {p : Program} {env : List (String × Result)} {r : Result}

theorem apply_iff {fn ty : String} {args : List Expr} :
    EvalIR p env (.apply fn args ty) r ↔
      ∃ f values, p.functions.find? (·.name == fn) = some f ∧
        EvalArgsIR p env args values ∧
        EvalBodyIR p (bindNames f.params values) f.steps f.returnValue r := by
  constructor
  · intro h
    cases h with
    | apply hf ha hb => exact ⟨_, _, hf, ha, hb⟩
  · rintro ⟨_, _, hf, ha, hb⟩
    exact .apply hf ha hb

theorem lowerCall_iff (file : File) (kind : String → RefKind)
    (names : List (String × String)) (fn : Name) (args : List Value) (ty : String)
    {f : Function} {values : List Result}
    (found : p.functions.find? (·.name == fn.text) = some f)
    (evaluated : EvalArgsIR p env
      (lowerArgs file kind names args (file.paramTypes fn.text)) values) :
    EvalIR p env (lowerValue file kind names (.call fn args) ty) r ↔
      EvalBodyIR p (bindNames f.params values) f.steps f.returnValue r := by
  rw [lowerValue, apply_iff]
  constructor
  · rintro ⟨_, _, hf, ha, hb⟩
    rw [found] at hf
    cases hf
    rw [evalArgsIR_det evaluated ha]
    exact hb
  · exact fun h => ⟨f, values, found, evaluated, h⟩

variable {answers : List Answer} {ret subject : Expr} {name ty : String} {pos : At}
  {arms : List (String × (List Step × Expr))} {steps : List Step} {calls : List Call}

theorem runsSelect_iff {tag : String} {fields : List (String × Result)}
    (subjectValue : EvalIR p env subject (.tag tag fields)) :
    RunsBodyIR p answers ret env (.select name ty pos subject arms :: steps) calls r ↔
      ∃ arm a before after, arms.find? (·.1 == tag) = some arm ∧
        RunsBodyIR p answers arm.2.2 env arm.2.1 before a ∧
        RunsBodyIR p answers ret ((name, a) :: env) steps after r ∧
        calls = before ++ after := by
  constructor
  · intro h
    cases h with
    | select hs hf ha hb =>
      cases evalIR_det subjectValue hs
      exact ⟨_, _, _, _, hf, ha, hb, rfl⟩
  · rintro ⟨_, _, _, _, hf, ha, hb, rfl⟩
    exact .select subjectValue hf ha hb

theorem runsBranch_iff (operator : Op) {left right : Expr} {x y : Result}
    (lhs : EvalIR p env left x) (rhs : EvalIR p env right y) :
    RunsBodyIR p answers ret env
      (.select name ty pos (.comparison operator left right) arms :: steps) calls r ↔
      ∃ arm a before after, arms.find? (·.1 == conditionTag operator x y) = some arm ∧
        RunsBodyIR p answers arm.2.2 env arm.2.1 before a ∧
        RunsBodyIR p answers ret ((name, a) :: env) steps after r ∧
        calls = before ++ after :=
  runsSelect_iff (.comparison lhs rhs)

end Buttermilk.IR
