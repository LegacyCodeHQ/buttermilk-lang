import Buttermilk.PredicateLambda
import Buttermilk.MatchPart

/-! A named predicate is represented by a choice of the lambda sites that can
produce it. Each choice holds the values read from the enclosing scope. Applying
the predicate dispatches to the body at its site with those captures. These
choices and functions use fresh names and are checked as core declarations. -/

namespace Buttermilk

structure PredicateAlias where
  name : Name
  item : Name
  limits : Option (Name × Name)
  apply : Name
  closure : Name
  argument : Name
  padding : Name
  extraPadding : Name

structure CaptureRefinement where
  subject : Name
  selected : Name
  choices : List ChoiceDecl

structure PredicateCase where
  aliasName : String
  tag : Name
  captures : List PartDecl
  refinements : List CaptureRefinement
  parameter : Name
  steps : List Step
  condition : Value

private def generated (text : String) : Name := ⟨text, ⟨0, 0⟩⟩

structure PredicateClosures where
  result : Name
  aliases : List PredicateAlias
  taken : List String

private def reserve (base : String) : StateM (List String) Name := do
  let name := matchedName (← get) (generated base) []
  modify (name.text :: ·)
  return name

def File.predicateClosures (file : File) : PredicateClosures :=
  let makePlan : StateM (List String) (Name × List PredicateAlias) := do
    let result ← reserve "PredicateResult"
    let aliases ← (file.decls.filterMap fun
      | .type t => t.body.predicateItem?.map fun item => (t.name, item, t.limits)
      | _ => none).mapM fun (name, item, limits) => do
      return ⟨name, item, limits, ← reserve "applyPredicate", ← reserve "predicateClosure",
        ← reserve "predicateItem", ← reserve "predicatePadding", ← reserve "predicatePadding"⟩
    return (result, aliases)
  let ((result, aliases), taken) := makePlan.run file.takenNames
  ⟨result, aliases, taken⟩

/-- Use a predicate as a condition without exposing the internal result type. -/
def PredicateAlias.test (alias : PredicateAlias) (result : Name) (closure argument : Value)
    (yes no : ConditionalBranch Value) (position : Position) : Value :=
  .ifValue ⟨.greater, position, false⟩ (.call alias.apply [closure, argument])
    (.number "0" position) result.text yes no position

/-- Re-establish the choice facts that held when the captured values were read. -/
private def CaptureRefinement.inBranch (known : CaptureRefinement) (inner : ConditionalBranch Value) :
    ConditionalBranch Value :=
  let arms := known.choices.map fun choice =>
    if choice.tag.text == known.selected.text then
      MatchArm.mk choice.tag inner.steps inner.result
    else ⟨choice.tag, none, .number "0" choice.tag.position⟩
  ⟨none, .matchValue known.subject [] arms known.subject.position⟩

private def PredicateCase.arm (site : PredicateCase) (alias : PredicateAlias) : MatchArm Value :=
  let captures : List Step := site.captures.map fun part =>
    .bind part.name part.type (.path alias.closure [part.name])
  let parameter : Step := .bind site.parameter alias.item (.path alias.argument [])
  let at_ := site.condition.position
  let result := Value.ifValue ⟨.greater, at_, false⟩ site.condition (.number "0" at_) joinedType
    ⟨none, .number "1" at_⟩ ⟨none, .number "0" at_⟩ at_
  let body := site.refinements.foldr CaptureRefinement.inBranch ⟨some site.steps, result⟩
  ⟨site.tag, some (captures ++ [parameter] ++ body.steps.getD []), body.result⟩

private def PredicateAlias.declarations (alias : PredicateAlias) (result : Name)
    (cases : List PredicateCase) : List Decl :=
  let cases := cases.filter (·.aliasName == alias.name.text)
  -- The core admits sums with at least two tags. Padding has no source-level
  -- constructor and is never selected by a predicate created by a program.
  let padding := if cases.isEmpty then [alias.padding, alias.extraPadding]
    else if cases.length == 1 then [alias.padding] else []
  let arms := cases.map (·.arm alias) ++ padding.map fun tag => ⟨tag, none, .number "0" tag.position⟩
  let choices := cases.map (fun site => ⟨site.tag, site.captures⟩) ++ padding.map (⟨·, []⟩)
  let apply : FnDecl := {
    entry := false
    name := alias.apply
    params := [⟨alias.closure, alias.name⟩, ⟨alias.argument, alias.item⟩]
    result := result
    needs := []
    steps := []
    returnValue := .matchValue alias.closure [] arms alias.apply.position
  }
  [.type ⟨alias.name, .choices choices, alias.limits, false, none⟩, .fn apply]

def PredicateClosures.declarations (plan : PredicateClosures) (cases : List PredicateCase) : List Decl :=
  if plan.aliases.isEmpty then [] else
    [.type ⟨plan.result, .stored (generated "int"), none, false, none⟩,
     .op ⟨plan.result, .short [⟨.greater, plan.result.position, false⟩]⟩] ++
      plan.aliases.flatMap (·.declarations plan.result cases)

end Buttermilk
