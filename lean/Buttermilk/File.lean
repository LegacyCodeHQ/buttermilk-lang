import Buttermilk.Type
import Buttermilk.Value

/-!
# Files

A file is its declarations, types and values, in the order they are written.
-/

namespace Buttermilk

-- #region file
/-- What a platform holds: a type, with the direction its values go, or an
operation Buttermilk calls. -/
inductive PlatformItem where
  /-- `in type Request: (body: Body)`: data the platform gives or takes. -/
  | type (direction : Direction) (decl : TypeDecl)
  /-- `fn print(value: any): unit`: an operation the agent implements. -/
  | op (decl : ContractOpDecl)
  deriving Repr

/-- A platform, `platform Http { in type Request: (body: Body) }`: what the world
outside Buttermilk provides, its data and its operations, in the order written
(notebook: reference/platforms). -/
structure PlatformDecl where
  name : Name
  items : List PlatformItem
  deriving Repr

/-- The platform's types, each with its direction. -/
def PlatformDecl.types (p : PlatformDecl) : List (Direction × TypeDecl) :=
  p.items.filterMap fun | .type d t => some (d, t) | .op _ => none

/-- The platform's operations. -/
def PlatformDecl.ops (p : PlatformDecl) : List ContractOpDecl :=
  p.items.filterMap fun | .op o => some o | .type .. => none

/-- The platform as what Buttermilk calls: its name and operations. -/
def PlatformDecl.contract (p : PlatformDecl) : ContractDecl := { name := p.name, ops := p.ops }

/-- A top-level declaration. -/
inductive Decl where
  | type (decl : TypeDecl)
  | value (decl : ValueDecl)
  | op (decl : OpDecl)
  | fn (decl : FnDecl)
  /-- A platform, its types and operations. -/
  | platform (decl : PlatformDecl)
  /-- A test, `test hello { handle((body = "hi")) }` (notebook: reference/tests). -/
  | test (decl : TestDecl)
  deriving Repr

/-- The types a declaration declares, a platform's included. -/
def Decl.typeDecls : Decl → List TypeDecl
  | .type t => [t]
  | .platform p => p.types.map (·.2)
  | _ => []

/-- An import, `import shapes { Circle, area }`: the file it names, by its name
and the names before it, `std.lists`, and the names it takes from it (notebook:
reference/imports). -/
structure Import where
  path : List Name
  names : List Name
  deriving Repr

/-- The file an import names, as written: `std.lists`. -/
def Import.module (i : Import) : String := ".".intercalate (i.path.map (·.text))

/-- A Buttermilk file: its declarations, in order. -/
structure File where
  /-- Its imports, before its declarations. -/
  imports : List Import := []
  decls : List Decl
  /-- Where the file ends, after its last character: where an error about the
  whole file, such as having no entry point (U13), points. -/
  endsAt : Position := ⟨1, 1⟩
  deriving Repr

/-- The file's type declarations, platform types included, in order. -/
def File.types (file : File) : List TypeDecl :=
  file.decls.flatMap Decl.typeDecls

/-- The file's platforms, in order. -/
def File.platforms (file : File) : List PlatformDecl :=
  file.decls.filterMap fun | .platform p => some p | _ => none

/-- The direction of the type of this name, when it is a platform type: of the first
type declared with the name, the one every rule finds by it (`typeNamed?`). A plain
type of the name has none, even when a platform type of the name follows it. -/
def File.platformDir? (file : File) (name : String) : Option Direction :=
  (file.decls.findSome? fun
    | .type t => if t.name.text == name then some none else none
    | .platform p => (p.types.find? (·.2.name.text == name)).map fun (d, _) => some d
    | _ => none).bind id

/-- The file's value declarations, in order. -/
def File.values (file : File) : List ValueDecl :=
  file.decls.filterMap fun | .value v => some v | _ => none

/-- The file's operation declarations, in order. -/
def File.ops (file : File) : List OpDecl :=
  file.decls.filterMap fun | .op d => some d | _ => none

/-- The file's functions, entry points included, in order. -/
def File.fns (file : File) : List FnDecl :=
  file.decls.filterMap fun | .fn f => some f | _ => none

/-- The file's functions not named `main`, whose names F7 keeps apart; M2 keeps
`main` to one. -/
def File.otherFns (file : File) : List FnDecl :=
  file.decls.filterMap fun | .fn f => if f.name.text == "main" then none else some f | _ => none

/-- The file's functions named `main`: at most one in a valid file (M2). -/
def File.mains (file : File) : List FnDecl :=
  file.fns.filter (·.name.text == "main")

/-- A type's function's name, as the file names it: `Money.doubled`. -/
def methodKey (type fn : String) : String := type ++ "." ++ fn

/-- The first function declared with this name, if any. -/
def File.fnNamed? (file : File) (name : String) : Option FnDecl :=
  file.fns.find? (·.name.text == name)

/-- The file's contracts, in order. -/
def File.contracts (file : File) : List ContractDecl :=
  (file.platforms.filter (!·.ops.isEmpty)).map PlatformDecl.contract

/-- The first contract declared with this name, if any. -/
def File.contractNamed? (file : File) (name : String) : Option ContractDecl :=
  file.contracts.find? (·.name.text == name)

/-- The file's tests, in order. -/
def File.tests (file : File) : List TestDecl :=
  file.decls.filterMap fun | .test t => some t | _ => none

/-- The types built into the language, as if every file declared them: `type
Count: int`, what a list's `count` gives (notebook: reference/lists). -/
def builtinTypes : List TypeDecl :=
  []

/-- The file's types, then the built-in ones. -/
def File.allTypes (file : File) : List TypeDecl := file.types ++ builtinTypes

/-- The first type declared with this name, if any. -/
def File.typeNamed? (file : File) (name : String) : Option TypeDecl :=
  file.allTypes.find? (·.name.text == name)

/-- Whether a declared type has signed 64-bit storage. -/
def File.isLong (file : File) (name : String) : Bool :=
  name == "long" || file.allTypes.any fun t => t.name.text == name && match t.body with
    | .stored r => r.text == "long"
    | _ => false

/-- The primitive a type is stored as, `int` for `type Minute: int in 0..<60`,
or nothing for a type with parts or choices. Inside a conversion, values have
this primitive as their type (notebook: reference/conversions). -/
def File.storedPrimitive (file : File) (name : String) : String :=
  match file.typeNamed? name with
  | some { body := .stored r, .. } => r.text
  | _ => ""
-- #endregion file

-- #region erase
/-- A numeric conversion reads a primitive. A list conversion reads a list path. -/
def TypeDecl.conversionOperandType (t : TypeDecl) : String :=
  match t.body with
  | .stored r => r.text
  | .list .. => t.name.text
  | _ => ""

def File.conversionOperandType (file : File) (type : String) : String :=
  ((file.typeNamed? type).map TypeDecl.conversionOperandType).getD ""

/-- Names with each position replaced. -/
def Value.mapNames (f : Position → Position) : List Name → List Name
  | [] => []
  | name :: names => ⟨name.text, f name.position⟩ :: Value.mapNames f names

mutual
/-- A value with each position replaced. -/
def Value.mapPositions (f : Position → Position) : Value → Value
  | .decimal digits position => .decimal digits (f position)
  | .number digits position => .number digits (f position)
  | .text s position => .text s (f position)
  | .parts fields position => .parts (Value.mapFields f fields) (f position)
  | .tag name fields => .tag ⟨name.text, f name.position⟩ (Value.mapFields f fields)
  | .path name names => .path ⟨name.text, f name.position⟩ (Value.mapNames f names)
  | .binary sym left right =>
    .binary { sym with position := f sym.position } (Value.mapPositions f left) (Value.mapPositions f right)
  | .call fn arguments => .call ⟨fn.text, f fn.position⟩ (Value.mapArgs f arguments)
  | .range left right position => .range (left.mapPositions f) (right.mapPositions f) (f position)
  | .list items position => .list (Value.mapArgs f items) (f position)
  | .listAppend target item methodName receiver =>
    .listAppend (Value.mapPositions f target) (Value.mapPositions f item) ⟨methodName.text, f methodName.position⟩ receiver
  | .method target fn arguments receiver =>
    .method (Value.mapPositions f target) ⟨fn.text, f fn.position⟩ (Value.mapArgs f arguments) receiver
  | .matchValue subject rest arms position =>
    .matchValue ⟨subject.text, f subject.position⟩ (rest.map fun n => ⟨n.text, f n.position⟩) (Value.mapArms f arms) (f position)
  | .matchCall fn arguments arms position =>
    .matchCall ⟨fn.text, f fn.position⟩ (Value.mapArgs f arguments) (Value.mapArms f arms) (f position)
  | .forValue item collection collectionType accumulator initial body position =>
    .forValue ⟨item.text, f item.position⟩ (Value.mapPositions f collection) collectionType
      ⟨accumulator.text, f accumulator.position⟩ (Value.mapPositions f initial)
      (Value.mapBranch f body) (f position)
  | .ifValue op left right type yes no position =>
    .ifValue { op with position := f op.position } (Value.mapPositions f left) (Value.mapPositions f right) type
      (Value.mapBranch f yes) (Value.mapBranch f no) (f position)
  | .convert type value => .convert ⟨type.text, f type.position⟩ (Value.mapPositions f value)

def Value.mapBranch (f : Position → Position) : ConditionalBranch Value → ConditionalBranch Value
  | ⟨none, result⟩ => ⟨none, Value.mapPositions f result⟩
  | ⟨some steps, result⟩ => ⟨some (Value.mapSteps f steps), Value.mapPositions f result⟩

def Value.mapArms (f : Position → Position) : List (MatchArm Value) → List (MatchArm Value)
  | [] => []
  | ⟨armTag, none, result⟩ :: arms =>
    ⟨⟨armTag.text, f armTag.position⟩, none, Value.mapPositions f result⟩ :: Value.mapArms f arms
  | ⟨armTag, some steps, result⟩ :: arms =>
    ⟨⟨armTag.text, f armTag.position⟩, some (Value.mapSteps f steps), Value.mapPositions f result⟩ ::
      Value.mapArms f arms

def Value.mapSteps (f : Position → Position) : List Step → List Step
  | [] => []
  | .bind name type value :: steps =>
    .bind ⟨name.text, f name.position⟩ ⟨type.text, f type.position⟩ (Value.mapPositions f value) ::
      Value.mapSteps f steps
  | .call platform operation arguments :: steps =>
    .call ⟨platform.text, f platform.position⟩ ⟨operation.text, f operation.position⟩
      (Value.mapArgs f arguments) :: Value.mapSteps f steps
  | .ask name type platform operation arguments :: steps =>
    .ask ⟨name.text, f name.position⟩ ⟨type.text, f type.position⟩
      ⟨platform.text, f platform.position⟩ ⟨operation.text, f operation.position⟩
      (Value.mapArgs f arguments) :: Value.mapSteps f steps

/-- Values with each position replaced. -/
def Value.mapArgs (f : Position → Position) : List Value → List Value
  | [] => []
  | v :: vs => Value.mapPositions f v :: Value.mapArgs f vs

/-- Parts given with each position replaced. -/
def Value.mapFields (f : Position → Position) : List (Name × Value) → List (Name × Value)
  | [] => []
  | (name, value) :: fields =>
    (⟨name.text, f name.position⟩, Value.mapPositions f value) :: Value.mapFields f fields
end

/-- A name with its position replaced. -/
def Name.mapPosition (f : Position → Position) (name : Name) : Name := ⟨name.text, f name.position⟩

/-- A type declaration with each position replaced. -/
def TypeDecl.mapPositions (f : Position → Position) (t : TypeDecl) : TypeDecl :=
  let part := fun (p : PartDecl) => ({ name := p.name.mapPosition f, type := p.type.mapPosition f } : PartDecl)
  { name := t.name.mapPosition f,
    body := match t.body with
      | .stored r => .stored (r.mapPosition f)
      | .parts ps => .parts (ps.map part)
      | .choices cs => .choices (cs.map fun c => { tag := c.tag.mapPosition f, parts := c.parts.map part })
      | .list item nonEmpty => .list (item.mapPosition f) nonEmpty
      | .range item => .range (item.mapPosition f),
    limits := t.limits.map fun (lo, hi) => (lo.mapPosition f, hi.mapPosition f)
    isSet := t.isSet
    mapItems := t.mapItems.map fun (key, value) => (key.mapPosition f, value.mapPosition f) }

/-- A contract's operation with each position replaced. -/
def ContractOpDecl.mapPositions (f : Position → Position) (o : ContractOpDecl) : ContractOpDecl :=
  { name := o.name.mapPosition f,
    params := o.params.map fun p => { name := p.name.mapPosition f, type := p.type.mapPosition f },
    result := o.result.mapPosition f,
    promises := o.promises.map fun p => { holds := p.holds.mapValues (·.mapPositions f), keyword := f p.keyword },
    assumes := o.assumes.map fun a => { a with keyword := f a.keyword } }

/-- A declaration with each position replaced. -/
def Decl.mapPositions (f : Position → Position) : Decl → Decl
  | .type t => .type (t.mapPositions f)
  | .platform p =>
    .platform { name := p.name.mapPosition f,
                items := p.items.map fun
                  | .type d t => .type d (t.mapPositions f)
                  | .op o => .op (o.mapPositions f) }
  | .value v => .value { name := v.name.mapPosition f, type := v.type.mapPosition f,
                         value := v.value.mapPositions f }
  | .op d =>
    let sym := fun (o : OpSym) => ({ op := o.op, position := f o.position } : OpSym)
    .op { type := d.type.mapPosition f,
          form := match d.form with
            | .short ops => .short (ops.map sym)
            | .defined o left right body =>
              .defined (sym o) (left.mapPosition f) (right.mapPosition f) (body.mapPositions f) }

  | .fn m =>
    let locate := fun (c : Predicate) => { c with
      subject := c.subject.mapPosition f, position := f c.position
      offsets := c.offsets.map fun o => { o with amount := o.amount.mapPosition f }
      parameter := c.parameter.map (Name.mapPosition f)
      fields := c.fields.map (fun (out, input) => (out.mapPosition f, input.mapPosition f))
      sumField := c.sumField.map (·.mapPosition f)
      field := c.field.map (·.mapPosition f)
      fieldTail := c.fieldTail.map (·.mapPosition f)
      fieldLiteral := c.fieldLiteral.map (·.mapPositions f)
      addend := c.addend.map (FieldAddend.mapPosition f) }
    .fn { entry := m.entry, name := m.name.mapPosition f,
            relations := m.relations.map locate, pre := m.pre.map locate, post := m.post.map locate,
            claims := m.claims.map fun c =>
              ({ holds := c.holds.mapValues (·.mapPositions f),
                 given := c.given.map (·.mapValues (·.mapPositions f)),
                 each := c.each.map fun e => ⟨e.item.mapPosition f, e.collection.mapPositions f⟩,
                 keyword := f c.keyword, form := c.form.map locate } : Claim),
            params := m.params.map fun p => { name := p.name.mapPosition f, type := p.type.mapPosition f },
            result := m.result.mapPosition f,
            needs := m.needs.map (Name.mapPosition f),
            unwraps := m.unwraps.map (Name.mapPosition f),
            steps := m.steps.map fun
              | .bind n t v => .bind (n.mapPosition f) (t.mapPosition f) (v.mapPositions f)
              | .call s o args => .call (s.mapPosition f) (o.mapPosition f) (args.map (Value.mapPositions f))
              | .ask n t s o args =>
                .ask (n.mapPosition f) (t.mapPosition f) (s.mapPosition f) (o.mapPosition f)
                  (args.map (Value.mapPositions f)),
            returnValue := m.returnValue.mapPositions f, method := m.method }
  | .test t =>
    .test { name := t.name.mapPosition f,
            lines := t.lines.map fun
              | .bind n ty v => .bind (n.mapPosition f) (ty.mapPosition f) (v.mapPositions f)
              | .run g args => .run (g.mapPosition f) (args.map (Value.mapPositions f))
              | .answer c o args v =>
                .answer (c.mapPosition f) (o.mapPosition f) (args.map (Value.mapPositions f))
                  (v.mapPositions f) }

/-- A file with each position replaced. -/
def File.mapPositions (f : Position → Position) (file : File) : File :=
  { imports := file.imports.map fun i =>
      { path := i.path.map (Name.mapPosition f), names := i.names.map (Name.mapPosition f) },
    decls := file.decls.map (Decl.mapPositions f), endsAt := f file.endsAt }

/-- What a file means, apart from positions: every position set to the same place.
Formatting moves text, so it changes positions and must change nothing else. -/
def File.erase (file : File) : File := file.mapPositions fun _ => ⟨0, 0⟩
-- #endregion erase

-- Keep the list definitions for proofs. Compiled lookups stop at the first
-- match without rebuilding every declaration list on each evaluation.
private def File.findFn (file : File) (name : String) : Option FnDecl :=
  file.decls.findSome? fun
    | .fn f => if f.name.text == name then some f else none
    | _ => none

@[csimp] private theorem File.findFn_eq : @File.fnNamed? = @File.findFn := by
  funext file name
  unfold fnNamed? fns findFn
  induction file.decls with
  | nil => rfl
  | cons d ds ih =>
    cases d <;> simp only [List.filterMap_cons, List.findSome?_cons, List.find?_cons] <;>
      simp_all <;> split <;> simp_all

private def File.findType (file : File) (name : String) : Option TypeDecl :=
  file.decls.findSome? fun
    | .type t => if t.name.text == name then some t else none
    | .platform p => p.items.findSome? fun
      | .type _ t => if t.name.text == name then some t else none
      | .op _ => none
    | _ => none

@[csimp] private theorem File.findType_eq : @File.typeNamed? = @File.findType := by
  funext file name
  simp only [typeNamed?, allTypes, builtinTypes, List.append_nil, types, List.find?_flatMap, findType]
  congr 1
  funext d
  cases d with
  | platform p =>
    simp only [Decl.typeDecls, PlatformDecl.types]
    induction p.items with
    | nil => rfl
    | cons i rest ih =>
      cases i <;> simp only [List.filterMap_cons, List.map_cons, List.findSome?_cons, List.find?_cons] <;>
        simp_all <;> split <;> simp_all
  | type t => simp [Decl.typeDecls]
  | _ => rfl

end Buttermilk
