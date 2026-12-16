import Buttermilk.Check

/-!
# Transpiling to TypeScript

A checked file as a TypeScript program that prints every top-level value
(notebook: targets/typescript). Types keep their names, every operation is a
function, values are `const` in an order where each follows what it uses, and the
file is a module.
-/

namespace ButtermilkText

open Buttermilk

-- #region typescript
/-- Words TypeScript does not take as a name for a value or a parameter, and names a
generated program needs for itself. -/
def tsReserved : List String :=
  ["break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete",
   "do", "else", "enum", "export", "extends", "false", "finally", "for", "function", "if",
   "import", "in", "instanceof", "new", "null", "return", "super", "switch", "this", "throw",
   "true", "try", "typeof", "var", "void", "while", "with", "yield", "let", "static",
   "implements", "interface", "package", "private", "protected", "public", "await",
   "arguments", "eval", "undefined", "NaN", "Infinity", "console", "globalThis", "process"]

/-- A value's or parameter's name in TypeScript: as written, with `_` after a word
TypeScript reserves. Buttermilk names have no `_`, so this clashes with nothing. -/
def tsName (name : String) : String :=
  if tsReserved.contains name then name ++ "_" else name

/-- The function for a type's operation: `Meters_plus`. -/
def tsOpName (type : String) : Op → String
  | .plus => type ++ "_plus"
  | .minus => type ++ "_minus"

/-- A type's parts as TypeScript object members. -/
def tsMembers (parts : List PartDecl) : List String :=
  parts.map fun p => s!"readonly {p.name.text}: {p.type.text}"

/-- A type declaration in TypeScript. -/
def tsType (t : TypeDecl) : String :=
  match t.body with
  | .stored _ => s!"type {t.name.text} = number & \{ readonly __type: \"{t.name.text}\" };"
  | .parts [] => s!"type {t.name.text} = \{};"
  | .parts ps => s!"type {t.name.text} = \{ {"; ".intercalate (tsMembers ps)} };"
  | .choices cs =>
    let choice := fun (c : ChoiceDecl) =>
      "  | { " ++ "; ".intercalate (s!"readonly $tag: \"{c.tag.text}\"" :: tsMembers c.parts) ++ " }"
    s!"type {t.name.text} =\n" ++ "\n".intercalate (cs.map choice) ++ ";"

mutual
/-- A value as a TypeScript expression, where a `type` is expected, with `params` the
parameters in scope. -/
def tsValue (file : File) (params : List String) : Value → String → String
  | .number text _, type => s!"{text.toNat!} as {type}"
  | .parts fields _, type => tsObject file params [] fields (file.partTypes type)
  | .tag tg fields, type =>
    tsObject file params [s!"$tag: \"{tg.text}\""] fields (file.choicePartTypes type tg.text)
  | .path head names, type =>
    if names.isEmpty && (choiceOf? file type head.text).isSome then
      s!"\{ $tag: \"{head.text}\" }"
    else names.foldl (fun text part => text ++ "." ++ part.text) (tsName head.text)
  | .binary sym left right, type =>
    s!"{tsOpName type sym.op}({tsValue file params left type}, {tsValue file params right type})"

/-- An object of parts, after the members so far, each at the type of the
part in its place. -/
def tsObject (file : File) (params : List String) (members : List String) :
    List (Name × Value) → List String → String
  | [], _ => if members.isEmpty then "{}" else "{ " ++ ", ".intercalate members ++ " }"
  | (name, value) :: fields, type :: types =>
    tsObject file params (members ++ [s!"{name.text}: {tsValue file params value type}"]) fields types
  | (name, value) :: fields, [] =>
    tsObject file params (members ++ [s!"{name.text}: {tsValue file params value ""}"]) fields []
end

/-- An `op` line's functions. -/
def tsOps (file : File) (d : OpDecl) : List String :=
  let type := d.type.text
  match d.form with
  | .short ops =>
    ops.map fun o =>
      s!"function {tsOpName type o.op}(a: {type}, b: {type}): {type} \{ " ++
        s!"return (a {o.op.symbol} b) as {type}; }"
  | .defined o left right body =>
    [s!"function {tsOpName type o.op}({tsName left.text}: {type}, {tsName right.text}: {type}): {type} \{\n" ++
      s!"  return {tsValue file [left.text, right.text] body type};\n}"]

/-- Visit a node after everything it depends on, adding each node once: `fuel` bounds
how deep the visits go, and a valid file has no loop to go round. -/
def visit (file : File) : Nat → List Node → Node → List Node
  | 0, done, _ => done
  | fuel + 1, done, n =>
    if done.contains n then done
    else
      let done := (n.deps file).foldl (visit file fuel) done
      if done.contains n then done else done ++ [n]

/-- The file's values in an order where each follows what it uses, directly or
through an operation: the dependencies of O8, each visited first. -/
def tsOrder (file : File) : List ValueDecl :=
  let nodes := file.values.foldl (fun done v => visit file (file.nodes.length + 1) done (.value v.name.text)) []
  nodes.filterMap fun
    | .value name => file.values.find? (·.name.text == name)
    | .op .. => none

/-- The function that writes a value as Buttermilk does. -/
def tsShow : String :=
  "function $show(v: unknown): string {\n" ++
  "  if (typeof v === \"number\") return String(v);\n" ++
  "  const o = v as { readonly [k: string]: unknown };\n" ++
  "  const parts = Object.keys(o).filter((k) => k !== \"$tag\").map((k) => `${k} = ${$show(o[k])}`);\n" ++
  "  if (\"$tag\" in o) return parts.length === 0 ? String(o.$tag) : `${String(o.$tag)}(${parts.join(\", \")})`;\n" ++
  "  return `(${parts.join(\", \")})`;\n" ++
  "}"

/-- `main`'s steps in TypeScript, each on its own line. -/
def tsSteps (file : File) : List Step → List String
  | [] => []
  | .bind name type value :: steps =>
    s!"  const {tsName name.text}: {type.text} = {tsValue file [] value type.text};" :: tsSteps file steps
  | .call service operation argument :: steps =>
    s!"  {service.text}.{operation.text}({tsValue file [] argument ""});" :: tsSteps file steps

/-- `main` as a TypeScript function, `$main`, given the services it needs. -/
def tsMain (file : File) (m : MainDecl) : String :=
  let params := ", ".intercalate (m.needs.map fun n => s!"{n.text}: ${n.text}")
  let code := match m.returnValue with
    | .number text _ => toString text.toNat!
    | _ => "1"
  s!"function $main({params}): number \{\n" ++
    "\n".intercalate (tsSteps file m.steps ++ [s!"  return {code};"]) ++ "\n}"

/-- What a `Console` is in TypeScript. -/
def tsConsole : String :=
  "type $Console = { readonly print: (value: unknown) => void };"

/-- A checked file with `main` as a TypeScript program that runs `main`, gives it
Node's console, and exits with its exit code. None for a file without `main`. -/
def typescript (file : File) : Option String :=
  match file.mains with
  | [] => none
  | m :: _ =>
    let types := file.types.map tsType
    let ops := file.ops.flatMap (tsOps file)
    let consts := (tsOrder file).map fun v =>
      s!"const {tsName v.name.text}: {v.type.text} = {tsValue file [] v.value v.type.text};"
    let services := m.needs.map fun _ => s!"\{ print: (value) => console.log($show(value)) }"
    let run := [
      "declare const process: { exitCode: number };",
      s!"process.exitCode = $main({", ".intercalate services});"]
    let sections := [types, [tsConsole], ops, consts, [tsMain file m], [tsShow], run, ["export {};"]].filter
      (!·.isEmpty)
    some ("// Generated by `buttermilk ts`.\n\n" ++ "\n\n".intercalate (sections.map ("\n".intercalate ·)))
-- #endregion typescript

end ButtermilkText
