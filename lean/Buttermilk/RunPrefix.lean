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
    (found : answers.find? (·.call == ⟨contract, operation, values.map Result.answerKey⟩) =
      some ⟨⟨contract, operation, values.map Result.answerKey⟩, value⟩) :
    RunPrefix p answers [.ask name type at_ contract operation arguments] env ((name, value) :: env)
      [⟨contract, operation, values⟩] := ⟨fun rest => .ask args found rest⟩

theorem RunPrefix.select
    (subjectValue : EvalIR p env subject (.tag tag fields))
    (selected : arms.find? (·.1 == tag) = some arm)
    (armRun : RunsBodyIR p answers arm.2.2 env arm.2.1 calls value) :
    RunPrefix p answers [.select name type at_ subject arms] env ((name, value) :: env) calls :=
  ⟨fun rest => .select subjectValue selected armRun rest⟩

theorem RunPrefix.fold
    (valuesEval : EvalIR p env collection values) (iterates : ForCursor.ofResult values = some cursor)
    (initialEval : EvalIR p env initial state)
    (folded : RunsFoldIR p answers env item accumulator body stepValue cursor state calls value) :
    RunPrefix p answers [.fold name type at_ collection item itemType accumulator initial body stepValue]
      env ((name, value) :: env) calls :=
  ⟨fun rest => .fold valuesEval iterates initialEval folded rest⟩

mutual
/-- A call-free execution is an evaluation usable as a pure expression. -/
theorem RunsBodyIR.toPure {p : Program} {answers : List Answer} :
    ∀ {ret env steps calls result}, RunsBodyIR p answers ret env steps calls result →
      calls = [] → EvalBodyIR p env steps ret result
  | _, _, _, _, _, .nil eval, _ => .ret eval
  | _, _, _, _, _, .bind eval rest, empty => .bind eval (rest.toPure empty)
  | _, _, _, _, _, .call .., empty => by contradiction
  | _, _, _, _, _, .ask .., empty => by contradiction
  | _, _, _, _, _, .select subject selected arm rest, empty => by
    obtain ⟨armEmpty, restEmpty⟩ := List.append_eq_nil_iff.mp empty
    exact .select subject selected (arm.toPure armEmpty) (rest.toPure restEmpty)
  | _, _, _, _, _, .fold values cursor initial folded rest, empty => by
    obtain ⟨foldEmpty, restEmpty⟩ := List.append_eq_nil_iff.mp empty
    exact .fold values cursor initial (folded.toPure foldEmpty) (rest.toPure restEmpty)
termination_by structural _ _ _ _ _ proof _ => proof

theorem RunsFoldIR.toPure {p : Program} {answers : List Answer} :
    ∀ {env item accumulator body stepValue cursor state calls result},
      RunsFoldIR p answers env item accumulator body stepValue cursor state calls result →
      calls = [] → EvalFoldIR p env item accumulator body stepValue cursor state result
  | _, _, _, _, _, _, _, _, _, .done h, _ => .done h
  | _, _, _, _, _, _, _, _, _, .next advancing first rest, empty => by
    obtain ⟨firstEmpty, restEmpty⟩ := List.append_eq_nil_iff.mp empty
    exact .next advancing (first.toPure firstEmpty) (rest.toPure restEmpty)
termination_by structural _ _ _ _ _ _ _ _ _ proof _ => proof
end

mutual
/-- A pure evaluation remains valid under any supplied platform answers. -/
theorem EvalBodyIR.toRun (p : Program) (answers : List Answer) :
    ∀ {env steps expr result}, EvalBodyIR p env steps expr result →
      RunsBodyIR p answers expr env steps [] result
  | _, _, _, _, .ret returned => .nil returned
  | _, _, _, _, .bind value rest => .bind value (EvalBodyIR.toRun p answers rest)
  | _, _, _, _, .select subject selected arm rest =>
    .select subject selected (EvalBodyIR.toRun p answers arm) (EvalBodyIR.toRun p answers rest)
  | _, _, _, _, .fold values cursor initial folded rest =>
    .fold values cursor initial (EvalFoldIR.toRun p answers folded) (EvalBodyIR.toRun p answers rest)
termination_by structural _ _ _ _ proof => proof

theorem EvalFoldIR.toRun (p : Program) (answers : List Answer)
    {env item accumulator body stepValue} :
    ∀ {cursor state result}, EvalFoldIR p env item accumulator body stepValue cursor state result →
      RunsFoldIR p answers env item accumulator body stepValue cursor state [] result
  | _, _, _, .done h => .done h
  | _, _, _, .next advance first rest =>
    .next advance (EvalBodyIR.toRun p answers first) (EvalFoldIR.toRun p answers rest)
termination_by structural _ _ _ proof => proof
end

end Buttermilk.IR
