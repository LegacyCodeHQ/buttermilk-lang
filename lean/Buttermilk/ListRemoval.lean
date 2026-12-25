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

def File.removalShape? (file : File) (result item : String) : Option RemovalShape := do
  let { body := .parts parts, .. } ← file.typeNamed? result | none
  if parts.length != 2 then none else do
    let removed ← parts.find? (·.name.text == "removed")
    let remaining ← parts.find? (·.name.text == "remaining")
    if removed.type.text != remaining.type.text then none else do
      let { body := .list actual false, .. } ← file.typeNamed? removed.type.text | none
      if actual.text != item then none
      else some ⟨removed.type.text, removed.name, remaining.name, parts⟩

def removalFold (operation item state skipped skipState : Name) (shape : RemovalShape)
    (items condition : Value) (steps : List Step) : Value :=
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
    branch (.forValue skipped (get removed) receiver skipState (.number "0" pos)
      ⟨none, .number "1" pos⟩ pos) keep ⟨some steps, decide⟩
  else decide
  .forValue item items receiver state (record fun _ => .list [] pos) ⟨if operation.text == removeOneName then none else some steps, body⟩ pos

end Buttermilk
