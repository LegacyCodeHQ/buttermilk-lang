import Buttermilk.IR

/-!
# Lowering matches

Lowering a function puts a match in the function's step list. Its subject is
read once, and its arm steps stay inside the corresponding IR arm. To preserve
evaluation order, an operand's computed value is stored before the next
operand starts.
-/

namespace Buttermilk.IR

private abbrev Lower := StateM Nat

private structure Computation where
  steps : List Step
  value : Expr

private def freshName : Lower String := do
  let next ← get
  set (next + 1)
  -- Source names cannot contain an underscore.
  pure s!"bmMatch{next}_"

private def save (position : Position) (type : String) (computation : Computation) :
    Lower Computation := do
  let name ← freshName
  pure ⟨computation.steps ++ [.bind name type (atOf position) computation.value],
    .ref .local name type⟩

private def scopedName (file : File) (kind : String → RefKind) (scope : ValueScope)
    (head : Name) (parts : List Name) : Expr :=
  match parts, scope.choices.lookup head.text with
  | part :: rest, some _ =>
    let base := lowerName file kind scope.values head []
    let partType := (scope.follow file head [part]).getD ""
    lowerParts file (.part base part.text partType) partType rest
  | _, _ => lowerName file kind scope.values head parts

private def platformArgument (file : File) (kind : String → RefKind) (scope : ValueScope) :
    Value → Expr
  | .path head parts => scopedName file kind scope head parts
  | _ => .number 0 ""

mutual
private def compute (file : File) (kind : String → RefKind) (scope : ValueScope) :
    Value → String → Lower Computation
  | .number text _, type => pure ⟨[], .number text.toInt! type⟩
  | .text text _, type => pure ⟨[], .text text type⟩
  | .parts fields _, type => do
    let (steps, fields) ← computeFields file kind scope fields (file.partTypes type)
    pure ⟨steps, .parts type fields⟩
  | .tag tag fields, type => do
    let (steps, fields) ← computeFields file kind scope fields (file.choicePartTypes type tag.text)
    pure ⟨steps, .tag type tag.text fields⟩
  | .path head parts, type =>
    if parts.isEmpty && (choiceOf? file type head.text).isSome then pure ⟨[], .tag type head.text []⟩
    else pure ⟨[], scopedName file kind scope head parts⟩
  | .binary op left right, type => do
    let a ← save left.position type (← compute file kind scope left type)
    let b ← save right.position type (← compute file kind scope right type)
    pure ⟨a.steps ++ b.steps,
      .call type op.op (if isStored file type then .primitive else .defined) a.value b.value⟩
  | .call name arguments, type => do
    let (steps, arguments) ← computeArgs file kind scope arguments (file.paramTypes name.text)
    pure ⟨steps, .apply name.text arguments type⟩
  | .list items _, type => do
    let itemType := (file.listItem? type).getD ""
    let (steps, items) ← computeArgs file kind scope items (List.replicate items.length itemType)
    pure ⟨steps, .list type items⟩
  | .method target name arguments receiver, type => do
    let key := methodKey receiver name.text
    let recv ← save target.position receiver (← compute file kind scope target receiver)
    let (steps, arguments) ← computeArgs file kind scope arguments ((file.paramTypes key).drop 1)
    pure ⟨recv.steps ++ steps, .apply key (recv.value :: arguments) type⟩
  | .matchValue subject arms position, type => do
    let arms ← computeArms file kind scope subject type arms
    let name ← freshName
    pure ⟨[.select name type (atOf position) (scopedName file kind scope subject []) arms],
      .ref .local name type⟩
termination_by value _ => sizeOf value

private def computeArgs (file : File) (kind : String → RefKind) (scope : ValueScope) :
    List Value → List String → Lower (List Step × List Expr)
  | [], _ => pure ([], [])
  | value :: rest, types => do
    let type := types.headD ""
    let value ← save value.position type (← compute file kind scope value type)
    let (steps, expressions) ← computeArgs file kind scope rest types.tail
    pure (value.steps ++ steps, value.value :: expressions)
termination_by values _ => sizeOf values

private def computeFields (file : File) (kind : String → RefKind) (scope : ValueScope) :
    List (Name × Value) → List String → Lower (List Step × List (String × Expr))
  | [], _ => pure ([], [])
  | (name, value) :: rest, types => do
    let type := types.headD ""
    let value ← save value.position type (← compute file kind scope value type)
    let (steps, fields) ← computeFields file kind scope rest types.tail
    pure (value.steps ++ steps, (name.text, value.value) :: fields)
termination_by fields _ => sizeOf fields

private def computeArms (file : File) (kind : String → RefKind) (scope : ValueScope)
    (subject : Name) (type : String) : List (MatchArm Value) → Lower (List (String × (List Step × Expr)))
  | [] => pure []
  | ⟨tag, none, value⟩ :: rest => do
    let value ← compute file kind (scope.select file subject tag) value type
    let rest ← computeArms file kind scope subject type rest
    pure ((tag.text, (value.steps, value.value)) :: rest)
  | ⟨tag, some steps, value⟩ :: rest => do
    let (steps, out) ← computeSteps file kind (scope.select file subject tag) steps
    let value ← compute file kind out value type
    let rest ← computeArms file kind scope subject type rest
    pure ((tag.text, (steps ++ value.steps, value.value)) :: rest)
termination_by arms => sizeOf arms

private def computeSteps (file : File) (kind : String → RefKind) (scope : ValueScope) :
    List Buttermilk.Step → Lower (List Step × ValueScope)
  | [] => pure ([], scope)
  | .bind name type value :: rest => do
    let value ← compute file kind scope value type.text
    let (steps, out) ← computeSteps file kind (scope.bind name.text type.text) rest
    pure (value.steps ++ .bind name.text type.text (atOf name.position) value.value :: steps, out)
  | .call contract operation arguments :: rest => do
    let args := arguments.map (platformArgument file kind scope)
    let (steps, out) ← computeSteps file kind scope rest
    pure (.call contract.text operation.text (atOf contract.position) args :: steps, out)
  | .ask name type contract operation arguments :: rest => do
    let args := arguments.map (platformArgument file kind scope)
    let nextScope := if name.text == "_" then scope else scope.bind name.text type.text
    let (steps, out) ← computeSteps file kind nextScope rest
    pure (.ask name.text type.text (atOf name.position) contract.text operation.text args :: steps, out)
termination_by steps => sizeOf steps
end

/-- Lower a function containing matches. The public source gate will use this
path once match evaluation in the source semantics is connected. -/
def lowerMatchFunction (file : File) (f : FnDecl) : Function :=
  let compile : Lower Function := do
    let kind := fnKind (f.params.map (·.name.text))
    let (steps, scope) ← computeSteps file kind { values := f.scope } f.steps
    let result ← compute file kind scope f.returnValue f.result.text
    pure { lowerFn file f with steps := steps ++ result.steps, returnValue := result.value }
  (compile.run 0).1

mutual
private def containsMatch : Value → Bool
  | .matchValue .. => true
  | .parts fields _ | .tag _ fields => fieldsContainMatch fields
  | .binary _ left right => containsMatch left || containsMatch right
  | .list args _ | .call _ args => argsContainMatch args
  | .method target _ args _ => containsMatch target || argsContainMatch args
  | _ => false

private def argsContainMatch : List Value → Bool
  | [] => false
  | value :: rest => containsMatch value || argsContainMatch rest

private def fieldsContainMatch : List (Name × Value) → Bool
  | [] => false
  | (_, value) :: rest => containsMatch value || fieldsContainMatch rest
end

private def stepsContainMatch : List Buttermilk.Step → Bool
  | [] => false
  | .bind _ _ value :: steps => containsMatch value || stepsContainMatch steps
  | .call .. :: steps | .ask .. :: steps => stepsContainMatch steps

/-- Lower functions containing matches through ordered IR steps. Match-free
declarations still use the usual lowering. -/
def lowerSource (source : String) (file : File) : Program :=
  { lower source file with functions := file.fns.map (fun f =>
      if stepsContainMatch f.steps || containsMatch f.returnValue then lowerMatchFunction file f
      else lowerFn file f) }

mutual
private theorem fitsContainsNoMatch {file : File} {test : Bool} {env : List (String × String)} :
    ∀ {v : Value} {type : String}, Fits file test env v type → containsMatch v = false
  | _, _, .number .. | _, _, .text .. | _, _, .path .. | _, _, .tagAlone .. => rfl
  | _, _, .parts _ _ _ h | _, _, .tag _ _ _ h => fieldsFitContainNoMatch h
  | _, _, .binary _ _ left right =>
    by simp [containsMatch, fitsContainsNoMatch left, fitsContainsNoMatch right]
  | _, _, .list _ _ _ h _ => itemsFitContainNoMatch h
  | _, _, .call _ _ _ h => argsFitContainNoMatch h
  | _, _, .method _ _ _ _ _ _ _ recv args =>
    by simp [containsMatch, fitsContainsNoMatch recv, argsFitContainNoMatch args]
termination_by structural _ _ h => h

private theorem itemsFitContainNoMatch {file : File} {test : Bool} {env : List (String × String)} :
    ∀ {values : List Value} {type : String}, FitsItems file test env values type → argsContainMatch values = false
  | _, _, .nil => rfl
  | _, _, .cons h rest => by simp [argsContainMatch, fitsContainsNoMatch h, itemsFitContainNoMatch rest]
termination_by structural _ _ h => h

private theorem argsFitContainNoMatch {file : File} {test : Bool} {env : List (String × String)} :
    ∀ {values : List Value} {params : List ParamDecl}, FitsArgs file test env values params → argsContainMatch values = false
  | _, _, .nil => rfl
  | _, _, .cons h rest => by simp [argsContainMatch, fitsContainsNoMatch h, argsFitContainNoMatch rest]
termination_by structural _ _ h => h

private theorem fieldsFitContainNoMatch {file : File} {test : Bool} {env : List (String × String)} :
    ∀ {fields : List (Name × Value)} {parts : List PartDecl},
    FitsParts file test env fields parts → fieldsContainMatch fields = false
  | _, _, .nil => rfl
  | _, _, .cons _ h rest => by simp [fieldsContainMatch, fitsContainsNoMatch h, fieldsFitContainNoMatch rest]
termination_by structural _ _ h => h
end

private theorem validStepsContainNoMatch (file : File) (needs : List String) (result : String)
    (returnValue : Value) : ∀ env steps, ValidSteps file needs result returnValue env steps →
      (stepsContainMatch steps || containsMatch returnValue) = false
  | _, [], h => fitsContainsNoMatch h
  | env, .bind name type value :: steps, h => by
    have rest := validStepsContainNoMatch file needs result returnValue ((name.text, type.text) :: env) steps h.2.2.2.2.2
    simpa [stepsContainMatch, fitsContainsNoMatch h.2.2.2.2.1] using rest
  | env, .call _ _ _ :: steps, h => validStepsContainNoMatch file needs result returnValue env steps h.2.2.2.2
  | env, .ask name type _ _ _ :: steps, h =>
    validStepsContainNoMatch file needs result returnValue (askScope env name.text type.text) steps h.2.2.2.2.2.2.2

/-- The checked programs accepted before match typing is enabled retain exactly
their existing IR. -/
theorem lowerSource_eq_lower (source : String) (file : File) (valid : Valid file) :
    lowerSource source file = lower source file := by
  unfold lowerSource
  suffices file.fns.map (fun f =>
      if stepsContainMatch f.steps || containsMatch f.returnValue then lowerMatchFunction file f
      else lowerFn file f) = (lower source file).functions by
    rw [this]
  simp only [lower]
  apply List.map_congr_left
  intro f member
  have fn := valid.2.2.2.2.2.2.2.2.1 f member
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, steps⟩ := fn
  simp [validStepsContainNoMatch file (f.needs.map (·.text)) f.result.text f.returnValue f.scope f.steps steps]

end Buttermilk.IR
