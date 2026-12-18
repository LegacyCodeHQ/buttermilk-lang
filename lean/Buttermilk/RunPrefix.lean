import Buttermilk.IR

/-! An IR prefix runs before a continuation. Prefix composition keeps calls in order. -/

namespace Buttermilk.IR

abbrev RuntimeEnv := List (String × Result)

/-- Executing the prefix extends the runtime state given to its continuation.
The calls made by the prefix precede all calls made by the continuation. -/
structure RunPrefix (p : Program) (answers : List Answer) (steps : List Step)
    (before after : RuntimeEnv) (calls : List Call) : Prop where
  run : ∀ {tail ret tailCalls result}, RunsBodyIR p answers ret after tail tailCalls result →
    RunsBodyIR p answers ret before (steps ++ tail) (calls ++ tailCalls) result

theorem RunPrefix.nil : RunPrefix p answers [] env env [] := ⟨fun rest => rest⟩

theorem RunPrefix.then (first : RunPrefix p answers firstSteps before middle firstCalls)
    (second : RunPrefix p answers secondSteps middle after secondCalls) :
    RunPrefix p answers (firstSteps ++ secondSteps) before after (firstCalls ++ secondCalls) := by
  constructor
  intro tail ret tailCalls result rest
  simpa only [List.append_assoc] using first.run (second.run rest)

theorem RunPrefix.bind (value : EvalIR p env expr r) :
    RunPrefix p answers [.bind name type at_ expr] env ((name, r) :: env) [] :=
  ⟨fun rest => .bind value rest⟩

theorem RunPrefix.call (args : EvalAllIR p env arguments values) :
    RunPrefix p answers [.call contract operation at_ arguments] env env
      [⟨contract, operation, values⟩] := ⟨fun rest => .call args rest⟩

theorem RunPrefix.ask (args : EvalAllIR p env arguments values)
    (found : answers.find? (·.call == ⟨contract, operation, values⟩) =
      some ⟨⟨contract, operation, values⟩, value⟩) :
    RunPrefix p answers [.ask name type at_ contract operation arguments] env ((name, value) :: env)
      [⟨contract, operation, values⟩] := ⟨fun rest => .ask args found rest⟩

theorem RunPrefix.select
    (subjectValue : EvalIR p env subject (.tag tag fields))
    (selected : arms.find? (·.1 == tag) = some arm)
    (armRun : RunsBodyIR p answers arm.2.2 env arm.2.1 calls value) :
    RunPrefix p answers [.select name type at_ subject arms] env ((name, value) :: env) calls :=
  ⟨fun rest => .select subjectValue selected armRun rest⟩

/-- A call-free execution is an evaluation usable as a pure expression. -/
theorem RunsBodyIR.toPure (run : RunsBodyIR p answers ret env steps calls result)
    (empty : calls = []) : EvalBodyIR p env steps ret result := by
  induction run with
  | nil eval => exact .ret eval
  | bind eval _ ih => exact .bind eval (ih empty)
  | call => contradiction
  | ask => contradiction
  | select subject selected _ _ arm rest =>
    obtain ⟨armEmpty, restEmpty⟩ := List.append_eq_nil_iff.mp empty
    exact .select subject selected (arm armEmpty) (rest restEmpty)

/-- A pure evaluation remains valid under any supplied platform answers. -/
theorem EvalBodyIR.toRun (p : Program) (answers : List Answer) :
    ∀ {env steps expr result}, EvalBodyIR p env steps expr result →
      RunsBodyIR p answers expr env steps [] result
  | _, _, _, _, .ret returned => .nil returned
  | _, _, _, _, .bind value rest => .bind value (EvalBodyIR.toRun p answers rest)
  | _, _, _, _, .select subject selected arm rest =>
    .select subject selected (EvalBodyIR.toRun p answers arm) (EvalBodyIR.toRun p answers rest)
termination_by structural _ _ _ _ proof => proof

end Buttermilk.IR
