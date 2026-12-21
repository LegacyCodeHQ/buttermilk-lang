import Buttermilk.CallBound
import Buttermilk.Intervals
import Buttermilk.Batch
import Buttermilk.SafeDeadline
import Buttermilk.Collect
import Buttermilk.Classify
import ButtermilkText.Nested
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
    | [.str op, x, y, .bool b] =>
      let cmp ← match op with
        | "<" => pure Op.less
        | "<=" => pure Op.lessEqual
        | "==" => pure Op.equal
        | _ => throw "expected <, <= or =="
      let key := (cmp, ← read x, ← read y)
      if (ctx.comparisons.lookup key).isSome then throw "duplicate comparison"
      ctx := { ctx with comparisons := (key, b) :: ctx.comparisons }
    | [.str "append", before, item, .str after] =>
      if !after.startsWith "$" then throw "invalid append premise"
      let xs ← read before
      let x ← read item
      if let some (ys, y, _) := ctx.append then
        if (ys == xs && y == x) || (ctx.extraAppends.lookup (xs,x)).isSome then throw "duplicate append"
        ctx := { ctx with extraAppends := ((xs,x), .text after) :: ctx.extraAppends }
      else ctx := { ctx with append := some (xs,x,.text after) }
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

private def checkFolds (p : IR.Program) (bindings : Env) (name : String)
    (spec : List Json) : Except String Unit := do
  let .arr inputs :: expected :: calls :: .arr raw :: rest := spec | throw "invalid folds"
  let some f := p.functions.find? (·.name == name) | throw "unknown fold function"
  if inputs.size != f.params.length || raw.isEmpty then throw "invalid fold inputs"
  let read := template bindings 64
  let mut loops : List Maps.Loop := []
  for plan in raw do
    let [.str label, source, seed, target, .arr cases] := (← plan.getArr?).toList
      | throw "invalid fold plan"
    let src ← read source
    let start ← read seed
    if cases.isEmpty || loops.any (fun l => l.label == label && (l.source == src && l.seed == start)) then
      throw "expected distinct folds with nonempty cases"
    let mut rules := []
    for r in cases do
      let row :: before :: after :: actions :: pre := (← r.getArr?).toList | throw "invalid fold case"
      let mut replies : List (Call × Result) := []
      let mut facts := []
      for fact in pre do
        if let [.str "answer", .str contract, .str op, .arr args, value] := (← fact.getArr?).toList then
          let key : Call := ⟨contract, op, ← args.toList.mapM read⟩
          if (replies.lookup key).isSome then throw "duplicate fold answer"
          replies := (key, ← read value) :: replies
        else facts := fact :: facts
      let ctx ← assumptions p bindings facts.reverse
      rules := (⟨← read row, ← read before, ← read after, ← events bindings actions, ctx, replies⟩ : Maps.Case) :: rules
    loops := ⟨label, src, start, ← read target, rules.reverse⟩ :: loops
  let env := IR.bindNames f.params (← inputs.toList.mapM read)
  let v ← Maps.walk p [] loops [] 256 (← assumptions p bindings rest) env f.steps f.returnValue
  if v.val.value != (← read expected) || v.val.events != (← events bindings calls) then
    throw "unexpected fold result or calls"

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

private def variables (p : IR.Program) (keyType : String) (fuel : Nat) (ty : String)
    (pattern : Result) : Except String (List String) := do
  let fields ← Nested.cells p fuel ty pattern
  if fields.any (fun (v, t) => v == "$key" && t != keyType) then throw "membership key type mismatch"
  return fields.map Prod.fst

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

private def checkCallBound (p : IR.Program) (fn : String) (path : List String)
    (platform : String) (ops : List String) (limit : Nat) : Except String Unit := do
  let some f := p.functions.find? (·.name == fn) | throw s!"unknown function {fn}"
  let some contract := p.contracts.find? (·.name == platform) | throw s!"unknown platform {platform}"
  if ops.isEmpty || ops.eraseDups != ops then throw "expected distinct operations"
  for op in ops do
    if !contract.operations.any (·.name == op) then throw s!"unknown operation {platform}.{op}"
  let mut steps := f.steps
  for name in path do
    let bodies := steps.filterMap fun step => match step with
      | .fold _ _ _ _ _ _ acc _ body _ => if acc == name then some body else none
      | _ => none
    let [body] := bodies | throw s!"expected one fold with accumulator {name}"
    steps := body
  let bound ← CallBound.certify (fun c op => c == platform && ops.contains op) 256 steps
  if bound.val > limit then throw s!"{fn}: call bound {bound.val} exceeds {limit}"

private def checkClassify (p : IR.Program) (name field : String) (tags : Classify.Tags)
    (marked : List String) : Except String Unit := do
  let some f := p.functions.find? (·.name == name) | throw s!"unknown function {name}"
  let [(_, input)] := f.params | throw "expected one input list"
  if !f.needs.isEmpty then throw "expected pure classification"
  let some xs := p.types.find? (·.name == input) | throw "unknown input type"
  let .list row false := xs.body | throw "expected a possibly empty list"
  let some record := p.types.find? (·.name == row) | throw "unknown row type"
  let .parts fields := record.body | throw "expected record rows"
  let some ty := fields.lookup field | throw s!"unknown field {field}"
  let some key := p.types.find? (·.name == ty) | throw "unknown field type"
  let .choices cases := key.body | throw "expected a choice field"
  if cases.isEmpty || cases.any (fun c => !c.2.isEmpty) then throw "expected payload-free field choices"
  if marked.eraseDups.length != marked.length || marked.any (fun m => !(cases.map Prod.fst).contains m) then
    throw "unknown or duplicate marked choice"
  let some output := p.types.find? (·.name == f.result) | throw "unknown result type"
  let .choices states := output.body | throw "expected three classification choices"
  let names := [tags.empty, tags.ordinary, tags.hit]
  if names.eraseDups.length != 3 || states.length != 3 ||
      states.any (fun s => !s.2.isEmpty || !names.contains s.1) then
    throw "expected three distinct classification result tags"
  let rules := cases.map fun (k, _) =>
    let parts := fields.map fun (n, _) =>
      (n, if n == field then Result.tag k [] else Result.text ("$" ++ n))
    (⟨.parts parts, marked.contains k⟩ : Classify.Row)
  discard <| Classify.certify p tags f.params rules f.steps f.returnValue

def verify (file : File) (text : String) : Except String String := do
  let p := IR.lowerSource "equations" file
  let rows ← (← Json.parse text).getArr?
  let mut bindings := []
  let mut checked := []
  for raw in rows do
    match (← raw.getArr?).toList with
    | [.str "callBound", .str fn, .arr path, .str platform, .arr ops, limit] =>
      let names ← path.toList.mapM Json.getStr?
      checkCallBound p fn names platform (← ops.toList.mapM Json.getStr?) (← limit.getNat?)
      checked := ("callBound " ++ String.intercalate "." (fn :: names)) :: checked
    | [.str "shape", .str name, .str expected] =>
      let actual ← shape p name
      if expected != actual then throw s!"{name} changed: {actual}"
    | [.str "let", .str name, value] =>
      if !name.startsWith "@" || (bindings.lookup name).isSome then throw s!"invalid binding {name}"
      bindings := (name, ← template bindings 64 value) :: bindings
    | [.str "classify", .str fn, .str field, .arr states, .arr marked] =>
      let [.str empty, .str ordinary, .str hit] := states.toList | throw "expected three result tags"
      let tags : Classify.Tags := ⟨empty, ordinary, hit⟩
      match checkClassify p fn field tags (← marked.toList.mapM Json.getStr?) with
      | .error e => throw s!"{fn}: {e}"
      | .ok _ => checked := ("classify " ++ fn) :: checked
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
    | .str "folds" :: .str name :: spec =>
      checkFolds p bindings name spec
      checked := ("folds " ++ name) :: checked
    | .str "maps" :: .str name :: spec =>
      checkMaps p bindings name spec
      checked := ("maps " ++ name) :: checked
    | .str "prove" :: .str label :: spec =>
      if checked.contains label then throw s!"duplicate equation {label}"
      match rule p bindings spec with
      | .ok _ => checked := label :: checked
      | .error e => throw s!"{label}: {e}"
    | [.str "table", .str fn, .arr inputs, .arr ranges] =>
      let some f := p.functions.find? (·.name == fn) | throw s!"unknown table {fn}"
      if inputs.size + 1 != f.params.length || ranges.isEmpty || !f.needs.isEmpty then
        throw s!"invalid table {fn}"
      let args ← inputs.toList.mapM (template bindings 64)
      let mut lo := 0
      for range in ranges do
        let [bound, expected] := (← range.getArr?).toList | throw "expected bound and result"
        let hi ← bound.getNat?
        if hi <= lo || hi > 65536 then throw "expected increasing bounds up to 65536"
        discard <| Intervals.certify p f args lo hi (← template bindings 64 expected)
        lo := hi
      checked := ("table " ++ fn) :: checked
    | [.str "deadline", .str fn, .arr inputs, delay, yes, no] =>
      let read := template bindings 64
      discard <| deadline p fn (← inputs.toList.mapM read) (← delay.getInt?) (← read yes) (← read no)
      checked := ("deadline " ++ fn) :: checked
    | [.str "safeDeadline", .str fn, .arr inputs, delay, yes, no] =>
      let read := template bindings 64
      discard <| safeDeadline p fn (← inputs.toList.mapM read) (← delay.getInt?) (← read yes) (← read no)
      checked := ("safeDeadline " ++ fn) :: checked
    | [.str "batch", .str fn, .arr inputs, source, seed, .str empty, .str full, .str field, .arr cases] =>
      if empty == full then throw "batch tags must differ"
      let some f := p.functions.find? (·.name == fn) | throw s!"unknown function {fn}"
      if cases.isEmpty || inputs.size != f.params.length || !f.needs.isEmpty then
        throw s!"invalid batch {fn}"
      let read := template bindings 64
      let mut rules := []
      for row in cases do
        let item :: contribution :: rest := (← row.getArr?).toList | throw "expected row, contribution"
        let ctx ← assumptions p bindings rest
        if ctx.answer.isSome || ctx.append.isSome || !ctx.comparisons.isEmpty then throw "expected only helper premises"
        let value ← match contribution with
          | .str "group" => do
            let [((_, args), .text "$after")] := ctx.given | throw "expected a group helper result"
            if !args.contains (.text "$before") then throw "missing group seed"
            pure (some (.text "#group"))
          | .arr xs => do
            if xs.size > 1 then throw "expected at most one item"
            xs[0]?.mapM read
          | _ => throw "expected a group or item list"
        rules := (⟨← read item, value, ctx.given⟩ : Collect.Rule) :: rules
      match Batch.certify p ⟨empty, full, field⟩ f.params (← inputs.toList.mapM read)
          (← read source) (← read seed) rules f.steps f.returnValue with
      | .error e => throw s!"{fn}: {e}"
      | .ok _ => checked := ("batch " ++ fn) :: checked
    | [.str "collect", .str fn, .arr inputs, source, seed, .arr cases] =>
      let some f := p.functions.find? (·.name == fn) | throw s!"unknown function {fn}"
      if cases.isEmpty || inputs.size != f.params.length || !f.needs.isEmpty then
        throw s!"invalid collection {fn}"
      let read := template bindings 64
      let mut rules := []
      for row in cases do
        let item :: .arr emitted :: rest := (← row.getArr?).toList | throw "expected row, output"
        let ctx ← assumptions p bindings rest
        if emitted.size > 1 || ctx.answer.isSome || ctx.append.isSome || !ctx.comparisons.isEmpty then
          throw "expected zero or one contribution and only helper premises"
        let value ← emitted[0]?.mapM read
        rules := (⟨← read item, value, ctx.given⟩ : Collect.Rule) :: rules
      match Collect.certify p f.params (← inputs.toList.mapM read) (← read source) (← read seed)
          rules f.steps f.returnValue with
      | .error e => throw s!"{fn}: {e}"
      | .ok _ => checked := ("collect " ++ fn) :: checked
    | .str kind :: .str fn :: pattern :: tail =>
      if kind == "lastLookup" || kind == "nestedChange" || kind == "nestedEdit" then
        let child :: spec := tail | throw "missing child pattern"
        match Nested.check p kind fn (← template bindings 64 pattern) (← template bindings 64 child) spec with
        | .error e => throw s!"{fn}: {e}"
        | .ok _ => checked := (kind ++ " " ++ fn) :: checked
        continue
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
