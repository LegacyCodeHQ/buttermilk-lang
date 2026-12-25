import Buttermilk.File

/-! List removal visits the items in order. It puts each item in exactly one of
the removed and remaining lists. -/

namespace Buttermilk

def removeOneName : String := "removeOne"
def removeAllName : String := "removeAll"

def isRemovalName (name : String) : Bool :=
  name == removeOneName || name == removeAllName

/-- The two outputs both keep the same, possibly-empty named list type. -/
structure RemovalShape where
  listType : String
  removed : Name
  remaining : Name
  parts : List PartDecl

/-- The reader represents removal using two conditional branches. This marker
keeps the surface expression distinct from an ordinary comparison. -/
def removalMarker : String := "#list removal"

def blockedRemovalName (operation : Name) : Name :=
  { operation with text := "#list removal " ++ operation.text }

def blockedRemovalOperation? (name : String) : Option String :=
  if name.startsWith "#list removal " then
    some (name.drop "#list removal ".length).toString
  else none

def removalShape (list : Name) : RemovalShape :=
  let removed : Name := ⟨"removed", ⟨0, 0⟩⟩
  let remaining : Name := ⟨"remaining", ⟨0, 0⟩⟩
  ⟨list.text, removed, remaining, [⟨removed, list⟩, ⟨remaining, list⟩]⟩

def RemovalShape.declaration (shape : RemovalShape) (name : Name) : Decl :=
  .type ⟨name, .parts shape.parts, none, false, none⟩

/-- The flag is one exactly when a copy went into the removed list. -/
def removedAny (shape : RemovalShape) (state skipped accumulator : Name) (position : Position) : Value :=
  .forValue skipped (.path state [shape.removed]) shape.listType accumulator (.number "0" position)
    ⟨none, .number "1" position⟩ position

def removalFold (operation item state skipped skipState : Name) (shape : RemovalShape)
    (items condition : Value) (steps : List Step) (collectionType : String := shape.listType) : Value :=
  let ⟨receiver, removed, remaining, parts⟩ := shape
  let pos := operation.position
  let get := fun field => Value.path state [field]
  let append := fun field => Value.listAppend (get field) (.path item []) operation receiver
  let record := fun values => Value.parts (parts.map fun p => (p.name, values p.name)) pos
  let keep := record fun field => if field.text == remaining.text then append field else get field
  let take := record fun field => if field.text == removed.text then append field else get field
  let branch := fun test yes no =>
    Value.ifValue ⟨.greater, pos, false⟩ test (.number "0" pos) joinedType ⟨none, yes⟩ no pos
  let decide := branch condition take ⟨none, keep⟩
  let body := if operation.text == removeOneName then
    -- At most one item can be in the removed list. If it is there, keep all
    -- further items without applying the predicate again.
    branch (removedAny shape state skipped skipState pos) keep ⟨some steps, decide⟩
  else decide
  .forValue item items collectionType state (record fun _ => .list [] pos) ⟨if operation.text == removeOneName then none else some steps, body⟩ pos

end Buttermilk
