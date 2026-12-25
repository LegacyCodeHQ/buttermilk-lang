import Lean.Data.Json
import Buttermilk.IR
import Buttermilk.Precondition

/-!
# The IR as JSON

What `buttermilk ir` writes (notebook: targets/ir): the IR of a checked file, as
JSON every target can read. `targets/ir.schema.json` describes the same shape.
-/

namespace ButtermilkText

open Lean (Json)
open Buttermilk.IR
open Buttermilk (Op isCountPart)

/-- Append expressions use target helpers that are independent of source grants. -/
def withAppendHelpers (file : Buttermilk.File) (program : Program) : Program :=
  let types := Buttermilk.Verification.walkFileValues file fun _ _ _ value =>
    match value with
    | .listAppend _ _ _ type => [type]
    | _ => []
  let helpers : List OpDecl := types.eraseDups.map fun type =>
    let position := ((file.typeNamed? type).map (·.name.position)).getD ⟨0, 0⟩
    { type, op := .append, at_ := atOf position, body := .primitive }
  { program with operations := program.operations ++ helpers }

-- #region ir-json
/-- A source position. -/
def atJson (a : At) : Json := Json.mkObj [("line", a.line), ("column", a.column)]

/-- An operation as written. -/
def opJson : Op → Json
  | .plus => "+"
  | .minus => "-"
  | .divide => "/"
  | .times => "*"
  | .first => "first"
  | .append => "append"
  | .equal => "=="
  | .notEqual => "!="
  | .less => "<"
  | .lessEqual => "<="
  | .greater => ">"
  | .greaterEqual => ">="

/-- What a name refers to. -/
def refKindJson : RefKind → String
  | .value => "value"
  | .local => "local"
  | .param => "param"

/-- Named parts of a type: each part's name and type. -/
def partsJson (parts : List (String × String)) : Json :=
  Json.arr (parts.map fun (name, type) => Json.mkObj [("name", name), ("type", type)]).toArray

mutual
/-- An IR value. -/
def exprJson (wide : String → Bool) : Expr → Json
  | .number n type =>
    Json.mkObj [(if wide type then ("long", Json.str (toString n)) else ("number", Lean.toJson n)), ("type", type)]
  | .decimal bits type => Json.mkObj [("double", Json.str (toString bits)), ("type", type)]
  | .text s type => Json.mkObj [("text", s), ("type", type)]
  | .convert type value => Json.mkObj [("convert", exprJson wide value), ("type", type)]
  | .parts type fields => Json.mkObj [("parts", fieldsJson wide fields), ("type", type)]
  | .tag type tag fields => Json.mkObj [("tag", tag), ("parts", fieldsJson wide fields), ("type", type)]
  | .ref kind name type => Json.mkObj [("ref", name), ("kind", refKindJson kind), ("type", type)]
  | .part base name type =>
    Json.mkObj [("part", if isCountPart name then "#list length" else name), ("of", exprJson wide base), ("type", type)]
  | .call type op kind left right =>
    Json.mkObj [("call", opJson op),
      ("kind", match kind with | .primitive => "primitive" | .defined => "defined"),
      ("type", type), ("left", exprJson wide left), ("right", exprJson wide right)]
  | .listAppend type target item =>
    Json.mkObj [("append", exprJson wide target), ("item", exprJson wide item), ("type", type)]
  | .range type at_ start upper =>
    Json.mkObj [("range", type), ("type", type), ("at", atJson at_),
      ("start", exprJson wide start), ("end", exprJson wide upper)]
  | .comparison op left right =>
    Json.mkObj [("compare", opJson op), ("type", conditionType.name), ("left", exprJson wide left), ("right", exprJson wide right)]
  | .apply fn arguments type =>
    Json.mkObj [("apply", fn), ("arguments", Json.arr (argsList wide arguments).toArray), ("type", type)]
  | .list type items => Json.mkObj [("list", Json.arr (argsList wide items).toArray), ("type", type)]

/-- Given parts: each part's name and value. -/
def fieldsJson (wide : String → Bool) : List (String × Expr) → Json
  | fields => Json.arr (fieldsList wide fields).toArray

/-- Given parts, one by one. -/
def fieldsList (wide : String → Bool) : List (String × Expr) → List Json
  | [] => []
  | (name, e) :: fields => Json.mkObj [("name", name), ("value", exprJson wide e)] :: fieldsList wide fields

/-- A call's values, one by one. -/
def argsList (wide : String → Bool) : List Expr → List Json
  | [] => []
  | e :: es => exprJson wide e :: argsList wide es
end

/-- A type. -/
def typeJson (t : TypeDecl) : Json :=
  Json.mkObj ([("name", Json.str t.name), ("builtin", Json.bool t.builtin),
    ("at", match t.at_ with | some a => atJson a | none => Json.null)] ++
    (if t.isSet then [("set", Json.bool true)] else []) ++
    (if t.isMap then [("map", Json.bool true)] else []) ++
    (match t.platform with | some d => [("platform", Json.str d)] | none => []) ++
    (match t.limits with
     | some (lo, hi) => [("limits", Json.mkObj [("from", Json.str (toString lo)), ("until", Json.str (toString hi))])]
     | none => []) ++
    match t.body with
    | .stored primitive => [("stored", Json.str primitive)]
    | .parts parts => [("parts", partsJson parts)]
    | .choices choices => [("choices", Json.arr (choices.map fun (tag, parts) =>
        Json.mkObj [("tag", tag), ("parts", partsJson parts)]).toArray)]
    | .range item => [("range", Json.str item)]
    | .list item nonEmpty => [("list", Json.str item), ("nonEmpty", Json.bool nonEmpty)])

/-- An operation. -/
def opDeclJson (wide : String → Bool) (d : OpDecl) : Json :=
  Json.mkObj ([("type", Json.str d.type), ("op", opJson d.op), ("at", atJson d.at_)] ++
    match d.body with
    | .primitive => [("primitive", Json.bool true)]
    | .defined left right body =>
      [("left", Json.str left), ("right", Json.str right), ("body", exprJson wide body)])

/-- A value a promise reads. -/
partial def promiseTermJson : PromiseTerm → Json
  | .param name parts => Json.mkObj [("param", name), ("parts", Json.arr (parts.map Json.str).toArray)]
  | .query operation arguments =>
    Json.mkObj [("query", operation), ("arguments", Json.arr (arguments.map promiseTermJson).toArray)]
  | .tag tag type parts =>
    Json.mkObj [("tag", tag), ("type", type),
      ("parts", Json.arr (parts.map fun (n, v) => Json.mkObj [("name", n), ("value", promiseTermJson v)]).toArray)]
  | .number text => Json.mkObj [("number", text)]
  | .text value => Json.mkObj [("text", value)]

/-- What a promise says. -/
partial def promiseJson : PromiseCondition → Json
  | .compare comparison left right =>
    Json.mkObj [("compare", comparison), ("left", promiseTermJson left), ("right", promiseTermJson right)]
  | .both left right => Json.mkObj [("and", Json.arr #[promiseJson left, promiseJson right])]
  | .either left right => Json.mkObj [("or", Json.arr #[promiseJson left, promiseJson right])]

/-- A contract and its operations, each with its parameters, its promises and its
assumptions. -/
def contractJson (c : Contract) : Json :=
  Json.mkObj [("name", c.name),
    ("operations", Json.arr (c.operations.map fun o =>
      Json.mkObj [("name", o.name),
        ("params", Json.arr (o.params.map fun p => Json.mkObj [("name", p.name), ("type", p.type)]).toArray),
        ("returns", o.returns),
        ("promises", Json.arr (o.promises.map promiseJson).toArray),
        ("assumes", Json.arr (o.assumes.map Json.str).toArray)]).toArray)]

/-- A top-level value. -/
def valueJson (wide : String → Bool) (v : ValueDecl) : Json :=
  Json.mkObj [("name", v.name), ("type", v.type), ("at", atJson v.at_), ("value", exprJson wide v.value)]

mutual
/-- One of a function's or arm's steps. -/
def stepJson (wide : String → Bool) : Step → Json
  | .bind name type at_ value =>
    Json.mkObj [("let", name), ("type", type), ("at", atJson at_), ("value", exprJson wide value)]
  | .call contract operation at_ arguments =>
    Json.mkObj [("contract", contract), ("operation", operation), ("at", atJson at_),
      ("arguments", Json.arr (arguments.map (exprJson wide)).toArray)]
  | .ask name type at_ contract operation arguments =>
    Json.mkObj [("let", name), ("type", type), ("at", atJson at_), ("contract", contract),
      ("operation", operation), ("arguments", Json.arr (arguments.map (exprJson wide)).toArray)]
  | .select name type at_ subject arms =>
    Json.mkObj [("let", name), ("type", type), ("at", atJson at_),
      ("match", exprJson wide subject), ("arms", Json.arr (armsList wide arms).toArray)]
  | .fold name type at_ collection item itemType accumulator initial body stepValue =>
    Json.mkObj [("let", name), ("type", type), ("at", atJson at_), ("for", exprJson wide collection),
      ("item", item), ("itemType", itemType), ("accumulator", accumulator), ("initial", exprJson wide initial),
      ("steps", Json.arr (stepsList wide body).toArray), ("result", exprJson wide stepValue)]

def stepsList (wide : String → Bool) : List Step → List Json
  | [] => []
  | step :: steps => stepJson wide step :: stepsList wide steps

def armsList (wide : String → Bool) : List (String × (List Step × Expr)) → List Json
  | [] => []
  | (tag, steps, result) :: arms =>
    Json.mkObj [("tag", tag), ("steps", Json.arr (stepsList wide steps).toArray),
      ("result", exprJson wide result)] :: armsList wide arms
end

/-- One of a test's lines before its call: a value of its own, or an answer. -/
def testStepJson (wide : String → Bool) : TestStep → Json
  | .bind name type at_ value =>
    Json.mkObj [("let", name), ("type", type), ("at", atJson at_), ("value", exprJson wide value)]
  | .answer contract operation at_ arguments value =>
    Json.mkObj [("contract", contract), ("operation", operation), ("at", atJson at_),
      ("arguments", Json.arr (arguments.map (exprJson wide)).toArray), ("returns", exprJson wide value)]

/-- A function, with its parameters, needs, steps and what it returns. -/
def functionJson (wide : String → Bool) (f : Function) : Json :=
  Json.mkObj [("name", f.name), ("entry", f.entry), ("at", atJson f.at_),
    ("params", partsJson f.params), ("result", f.result),
    ("needs", Json.arr (f.needs.map Json.str).toArray),
    ("steps", Json.arr (f.steps.map (stepJson wide)).toArray), ("returnValue", exprJson wide f.returnValue),
    ("method", f.method)]

/-- A test: its values, then its call to an entry point. -/
def testJson (wide : String → Bool) (t : Test) : Json :=
  Json.mkObj [("name", t.name), ("at", atJson t.at_),
    ("steps", Json.arr (t.steps.map (testStepJson wide)).toArray), ("call", exprJson wide t.call)]

/-- A declaration's JSON with the file it is declared in. -/
def inFile (fileOf : String → String) (name : String) (j : Json) : Json :=
  j.setObjVal! "file" (fileOf name)

/-- The program's IR as JSON. `fileOf` gives the file each declaration is in, by its
name, `""` for a built-in; `files` lists the program's files, each after those it
imports, with what each imports (notebook: reference/imports). -/
def programJson (p : Program) (fileOf : String → String := fun _ => "")
    (files : List (String × List (String × List String)) := []) : Json :=
  let wide := p.isLong
  Json.mkObj [("version", p.version), ("source", p.source),
    ("files", Json.arr (files.map fun (name, imports) => Json.mkObj [("name", name),
      ("imports", Json.arr (imports.map fun (file, names) => Json.mkObj [("file", file),
        ("names", Json.arr (names.map Json.str).toArray)]).toArray)]).toArray),
    ("types", Json.arr (p.types.map fun t => inFile (if t.builtin then fun _ => "" else fileOf) t.name (typeJson t)).toArray),
    ("operations", Json.arr (p.operations.map fun o => inFile fileOf o.type (opDeclJson wide o)).toArray),
    ("contracts", Json.arr (p.contracts.map fun c => inFile fileOf c.name (contractJson c)).toArray),
    ("values", Json.arr (p.values.map fun v => inFile fileOf v.name (valueJson wide v)).toArray),
    ("functions", Json.arr (p.functions.map fun f => inFile fileOf f.name (functionJson wide f)).toArray),
    ("tests", Json.arr (p.tests.map (testJson wide)).toArray)]
-- #endregion ir-json

end ButtermilkText
