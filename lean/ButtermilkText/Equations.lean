import Lean.Data.Json
import Buttermilk.Symbolic

namespace ButtermilkText.Equations
open Buttermilk Buttermilk.Symbolic
open Lean (Json)

private def template (bindings : Env) : Nat → Json → Except String Result
  | 0, _ => .error "template nesting limit"
  | _ + 1, .str s => do
    if s.startsWith "@" then
      let some v := bindings.lookup s | throw s!"unknown binding {s}"
      return v
    if s.startsWith "$" then return .text s
    return .tag s []
  | fuel + 1, .arr xs => do
    if xs.isEmpty then return .list []
    let some (Json.str tag) := xs[0]? | throw "expected tag or empty record name"
    if xs.size % 2 == 0 then throw "unpaired field"
    let mut fields := []
    for i in [1:xs.size:2] do
      let some (Json.str name) := xs[i]? | throw "expected field name"
      let some arg := xs[i+1]? | throw "missing field"
      fields := (name, ← template bindings fuel arg) :: fields
    if tag == "" then return .parts fields.reverse
    return .tag tag fields.reverse
  | _, _ => .error "expected a template"

private def shape (p : IR.Program) (name : String) : Except String String := do
  let some t := p.types.find? (·.name == name) | throw s!"unknown type {name}"
  let names := fun (fs : List (String × String)) =>
    String.intercalate "," (fs.map fun (k, v) => k ++ ":" ++ v)
  match t.body with
  | .parts fs => return names fs
  | .choices cs => return String.intercalate "|" (cs.map fun (k, fs) =>
      if fs.isEmpty then k else k ++ "(" ++ names fs ++ ")")
  | _ => throw s!"expected a record or choice {name}"

private def rule (p : IR.Program) (bindings : Env) (spec : List Json) : Except String Unit := do
  let .str name :: .arr inputs :: expected :: rest := spec | throw "expected function, inputs, result"
  let read := template bindings 64
  let mut ctx : Context := {}
  for raw in rest do
    match (← raw.getArr?).toList with
    | [.str "given", .str fn, .arr args, result] =>
      let some f := p.functions.find? (·.name == fn) | throw s!"unknown helper {fn}"
      if ctx.given.isSome || args.size != f.params.length || f.entry || !f.needs.isEmpty then
        throw s!"invalid helper premise {fn}"
      ctx := { ctx with given := some (fn, ← args.toList.mapM read, ← read result) }
    | [.str "answer", .str contract, .str op, .arr args, result] =>
      if ctx.answer.isSome then throw "duplicate platform answer"
      ctx := { ctx with answer := some (⟨contract, op, ← args.toList.mapM read⟩, ← read result) }
    | _ => throw "invalid premise"
  discard <| certify p ctx name (← inputs.toList.mapM read) (← read expected)

def verify (file : File) (text : String) : Except String String := do
  let p := IR.lowerSource "equations" file
  let rows ← (← Json.parse text).getArr?
  let mut bindings := []
  let mut checked := []
  for raw in rows do
    match (← raw.getArr?).toList with
    | [.str "shape", .str name, .str expected] =>
      let actual ← shape p name
      if expected != actual then throw s!"{name} changed: {actual}"
    | [.str "let", .str name, value] =>
      if !name.startsWith "@" || (bindings.lookup name).isSome then throw s!"invalid binding {name}"
      bindings := (name, ← template bindings 64 value) :: bindings
    | [.str "value", .str name, value] =>
      let global ← expr p {} 256 [] (.ref .value name "")
      let expected ← template bindings 64 value
      if global.val != expected then throw s!"{name}: expected {expected.show}, got {global.val.show}"
    | .str "prove" :: .str label :: spec =>
      if checked.contains label then throw s!"duplicate equation {label}"
      match rule p bindings spec with
      | .ok _ => checked := label :: checked
      | .error e => throw s!"{label}: {e}"
    | _ => throw "invalid equation row"
  if checked.isEmpty then throw "no equations"
  return s!"{checked.length} symbolic equations verified: " ++ String.intercalate ", " checked.reverse

end ButtermilkText.Equations
