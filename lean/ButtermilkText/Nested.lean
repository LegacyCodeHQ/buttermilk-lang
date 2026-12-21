import Buttermilk.NestedEdit
import Buttermilk.NestedChange
import Buttermilk.LastLookup
import Lean.Data.Json

namespace ButtermilkText.Nested
open Buttermilk Buttermilk.Symbolic
open Lean (Json)

private def typeBody (p : IR.Program) (name : String) : Except String IR.TypeBody := do
  let some t := p.types.find? (·.name == name) | throw s!"unknown type {name}"
  return t.body

private def element (p : IR.Program) (ty : String) : Except String String := do
  let .list item _ ← typeBody p ty | throw s!"expected a list at {ty}"
  return item

/-- Infer each cell type from its position. A record template must span
every field, with no constants or equality constraints on its payload. -/
def cells (p : IR.Program) : Nat → String → Result → Except String (List (String × String))
  | 0, _, _ => .error "template nesting limit"
  | _ + 1, ty, .text v => return [(v, ty)]
  | n + 1, ty, .parts fields => do
    let .parts parts ← typeBody p ty | throw s!"expected record {ty}"
    if fields.map Prod.fst != parts.map Prod.fst then throw s!"incomplete row for {ty}"
    let mut names := []
    for ((_, val), (_, fieldType)) in fields.zip parts do
      names := names ++ (← cells p n fieldType val)
    return names
  | _, _, _ => .error "expected an unrestricted row pattern"

private def row (p : IR.Program) (collection key : String) (pattern : Result) :
    Except String (List (String × String)) := do
  let .stored "string" ← typeBody p key | throw s!"expected a text key at {key}"
  let fields ← cells p 64 (← element p collection) pattern
  let names := fields.map Prod.fst
  if fields.lookup "$key" != some key || names.eraseDups.length != names.length then
    throw s!"expected a $key of type {key} and distinct payload variables"
  return fields

private def tags (p : IR.Program) (ty hit miss : String) : Except String Unit := do
  let .choices choices ← typeBody p ty | throw "expected a choice result"
  if hit == miss || (choices != [(hit, []), (miss, [])] && choices != [(miss, []), (hit, [])]) then
    throw s!"expected two distinct tags of {ty}"

/-- Parent and child bindings coexist in a nested search. Give their
independent variables disjoint names, including the payloads of each tag. -/
private def changePatterns (p : IR.Program) (value : String) (inner : Result) (raw : Array Json) :
    Except String (List (Result × Bool)) := do
  let .choices choices ← typeBody p value | throw "expected a choice in $value"
  let mut cases := []
  let mut seen := []
  for entry in raw do
    let [.str name, .bool active] := (← entry.getArr?).toList | throw "expected [tag, boolean]"
    let some fields := choices.lookup name | throw s!"unknown {value} tag {name}"
    if seen.contains name then throw s!"duplicate {value} tag {name}"
    seen := name :: seen
    let payload := fields.map fun (k, _) => (k, Result.text ("$payload:" ++ k))
    let pattern := inst (fun k =>
      if k == "$key" then .text k else if k == "$value" then .tag name payload
      else .text ("$inner:" ++ k)) inner
    cases := (pattern, active) :: cases
  if cases.isEmpty || cases.length != choices.length then throw s!"expected every {value} tag exactly once"
  return cases.reverse

def check (p : IR.Program) (kind fn : String) (outer inner : Result)
    (spec : List Json) : Except String Unit := do
  let some f := p.functions.find? (·.name == fn) | throw s!"unknown function {fn}"
  let (_, collection) :: (_, path) :: (_, key) :: extra := f.params
    | throw "expected a list and two keys"
  let parent ← row p collection path outer
  let some children := parent.lookup "$children" | throw "missing $children"
  let child ← row p children key inner
  match kind, extra, spec with
  | "lastLookup", [], [.str helper, .str hit, .str miss] =>
    let some g := p.functions.find? (·.name == helper) | throw s!"unknown helper {helper}"
    if g.params.map Prod.snd != [children, key] || g.result != f.result then
      throw "incompatible membership helper"
    tags p f.result hit miss
    discard <| LastLookup.certify p fn helper outer inner hit miss
  | "nestedChange", [], [.arr cases, .str hit, .str miss] =>
    tags p f.result hit miss
    let some value := child.lookup "$value" | throw "missing $value"
    let patterns ← changePatterns p value inner cases
    let parentRow := inst (fun k =>
      if k == "$key" then .text "$parent" else if k == "$children" then .text k
      else .text ("$outer:" ++ k)) outer
    discard <| NestedChange.certify p parentRow patterns hit miss f.params f.steps f.returnValue
  | "nestedEdit", [(_, choice)], [] =>
    if f.result != collection || child.lookup "$value" != some choice then
      throw "expected a list-preserving edit with a choice matching $value"
    discard <| NestedEdit.certify p outer inner f.params f.steps f.returnValue
  | _, _, _ => throw s!"invalid {kind} arguments"

end ButtermilkText.Nested
