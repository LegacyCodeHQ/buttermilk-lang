import Buttermilk.Maps
import Lean.Data.Json
import Buttermilk.Selective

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
  | _ + 1, .num n => do
    let value ← (Json.num n).getInt?
    return .number value
  | fuel + 1, .arr xs => do
    if let some (Json.str "#list") := xs[0]? then
      return .list (← xs.toList.tail.mapM (template bindings fuel))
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

private def assumptions (p : IR.Program) (bindings : Env) (rest : List Json) : Except String Context := do
  let read := template bindings 64
  let mut ctx : Context := {}
  for raw in rest do
    match (← raw.getArr?).toList with
    | [.str "given", .str fn, .arr args, result] =>
      let some f := p.functions.find? (·.name == fn) | throw s!"unknown helper {fn}"
      if args.size != f.params.length || f.entry || !f.needs.isEmpty then
        throw s!"invalid helper premise {fn}"
      let key := (fn, ← args.toList.mapM read)
      if (ctx.given.lookup key).isSome then throw s!"duplicate helper premise {fn}"
      ctx := { ctx with given := (key, ← read result) :: ctx.given }
    | [.str "append", before, item, .str after] =>
      if ctx.append.isSome || !after.startsWith "$" then throw "invalid append premise"
      ctx := { ctx with append := some (← read before, ← read item, .text after) }
    | [.str "answer", .str contract, .str op, .arr args, result] =>
      if ctx.answer.isSome then throw "duplicate platform answer"
      ctx := { ctx with answer := some (⟨contract, op, ← args.toList.mapM read⟩, ← read result) }
    | _ => throw "invalid premise"
  return ctx

private def rule (p : IR.Program) (bindings : Env) (spec : List Json) : Except String Unit := do
  let .str name :: .arr inputs :: expected :: rest := spec | throw "expected function, inputs, result"
  let read := template bindings 64
  let ctx ← assumptions p bindings rest
  discard <| certify p ctx name (← inputs.toList.mapM read) (← read expected)

private def events (bindings : Env) (raw : Json) : Except String (List Maps.Event) := do
  (← raw.getArr?).toList.mapM fun e => do
    if let .str s := e then return .loop s
    let [.str contract, .str op, .arr args] := (← e.getArr?).toList | throw "invalid map call"
    return .call ⟨contract, op, ← args.toList.mapM (template bindings 64)⟩

private def checkMaps (p : IR.Program) (bindings : Env) (name : String)
    (spec : List Json) : Except String Unit := do
  let .arr inputs :: expected :: calls :: .arr raw :: rest := spec | throw "invalid maps"
  let some f := p.functions.find? (·.name == name) | throw "unknown map function"
  if inputs.size != f.params.length then throw "wrong number of map inputs"
  let scope := ("@needle", Result.text "#needle") :: bindings
  let read := template scope 64
  let ctx ← assumptions p scope rest
  let mut plans : List Maps.Plan := []
  for plan in raw do
    let input :: .str output :: item :: replacement :: actions :: mode := (← plan.getArr?).toList
      | throw "invalid map plan"
    let guarded ← match mode with
      | [] => pure false
      | [.str "guarded"] => pure true
      | _ => throw "invalid map guard"
    let source ← read input
    if !output.startsWith "$" || plans.any (fun m => m.output == output || m.input == source) then
      throw "expected distinct map inputs and outputs"
    plans := ⟨source, output, ← read item, ← read replacement, ← events scope actions, guarded⟩ :: plans
  let env := IR.bindNames f.params (← inputs.toList.mapM read)
  let v ← Maps.run p plans 256 ctx env f.steps f.returnValue
  if v.val.value != (← read expected) || v.val.events != (← events scope calls) then
    throw "unexpected map result or calls"

/-- A row pattern must span the whole item type. Literal filters and
repeated variables could silently restrict the list covered by induction. -/
private def variables (p : IR.Program) (keyType : String) :
    Nat → String → Result → Except String (List String)
  | 0, _, _ => .error "membership nesting limit"
  | _ + 1, ty, .text v => do
    if v == "$key" && ty != keyType then throw "membership key type mismatch"
    return [v]
  | fuel + 1, ty, .parts fields => do
    let some decl := p.types.find? (·.name == ty) | throw s!"unknown item type {ty}"
    let .parts parts := decl.body | throw s!"expected record {ty}"
    if fields.map Prod.fst != parts.map Prod.fst then throw s!"incomplete row for {ty}"
    let mut names := []
    for ((_, val), (_, fieldType)) in fields.zip parts do
      names := names ++ (← variables p keyType fuel fieldType val)
    return names
  | _, _, _ => .error "expected an unrestricted membership pattern"

private def validateSearch (p : IR.Program) (f : IR.Function) (pattern : Result)
    (hit miss : String) : Except String Unit := do
  let [(_, collection), (_, key)] := f.params | throw "expected collection and key"
  let some list := p.types.find? (·.name == collection) | throw "missing collection type"
  let .list item _ := list.body | throw "expected a list"
  let some k := p.types.find? (·.name == key) | throw "missing key type"
  let .stored "string" := k.body | throw "expected a text key"
  let names ← variables p key 64 item pattern
  if !names.contains "$key" || names.eraseDups.length != names.length then
    throw "expected one $key and distinct payload variables"
  let result ← shape p f.result
  if hit == miss || (result != hit ++ "|" ++ miss && result != miss ++ "|" ++ hit) then
    throw "expected two distinct membership tags"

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
    | [.str "membership", .str fn, pattern, .str hit, .str miss] =>
      let some f := p.functions.find? (·.name == fn) | throw s!"unknown search {fn}"
      let row ← template bindings 64 pattern
      validateSearch p f row hit miss
      match Membership.certify p row hit miss f.params f.steps f.returnValue with
      | .error e => throw s!"{fn}: {e}"
      | .ok _ => checked := ("membership " ++ fn) :: checked
    | [.str "value", .str name, value] =>
      let global ← expr p {} 256 [] (.ref .value name "")
      let expected ← template bindings 64 value
      if global.val != expected then throw s!"{name}: expected {expected.show}, got {global.val.show}"
    | .str "maps" :: .str name :: spec =>
      checkMaps p bindings name spec
      checked := ("maps " ++ name) :: checked
    | .str "prove" :: .str label :: spec =>
      if checked.contains label then throw s!"duplicate equation {label}"
      match rule p bindings spec with
      | .ok _ => checked := label :: checked
      | .error e => throw s!"{label}: {e}"
    | .str kind :: .str fn :: pattern :: tail =>
      let some f := p.functions.find? (·.name == fn) | throw s!"unknown edit {fn}"
      let (_, collection) :: (_, key) :: extra := f.params | throw "expected collection and key"
      let some list := p.types.find? (·.name == collection) | throw "missing collection type"
      let .list item _ := list.body | throw "expected a list"
      let some k := p.types.find? (·.name == key) | throw "missing key type"
      let .stored "string" := k.body | throw "expected a text key"
      let row ← template bindings 64 pattern
      let names ← variables p key 64 item row
      if !names.contains "$key" || names.contains "$choice" || names.eraseDups.length != names.length then
        throw "expected one $key and distinct payload variables"
      let new ← match kind, extra, tail with
        | "filter", [], [] => pure row
        | "update", [_], [value] => template bindings 64 value
        | _, _, _ => throw "invalid edit arguments"
      match Selective.certify p row new (kind == "filter") f.params f.steps f.returnValue with
      | .error e => throw s!"{fn}: {e}"
      | .ok _ => checked := (kind ++ " " ++ fn) :: checked
    | _ => throw "invalid equation row"
  if checked.isEmpty then throw "no equations"
  return s!"{checked.length} symbolic equations verified: " ++ String.intercalate ", " checked.reverse

end ButtermilkText.Equations
