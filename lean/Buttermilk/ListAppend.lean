import Buttermilk.ListRemoval
import Buttermilk.ListCount
import Buttermilk.MapLookup

/-! Append adds exactly one item to the end of an immutable list.
The receiver and result have the same named list type. -/

namespace Buttermilk

def appendModule : String := "std.lists"
def appendName : String := "appendItem"

def importsAppend (imports : List Import) : Bool :=
  imports.any fun i => i.module == appendModule && i.names.any (·.text == appendName)

def isListExport (name : String) : Bool :=
  name == appendName || name == countName || isRemovalName name

def importsCount (imports : List Import) : Bool :=
  imports.any fun i => i.module == appendModule && i.names.any (·.text == countName)

def importsRemoval (imports : List Import) (name : String) : Bool :=
  isRemovalName name && imports.any fun i => i.module == appendModule && i.names.any (·.text == name)

/-- A primitive-only import takes no source declarations from the module. -/
def Import.takesSource (i : Import) : Bool :=
  if i.module == appendModule then i.names.any fun n => !isListExport n.text
  else if i.module == setModule then i.names.any fun n => !isSetExport n.text
  else i.module != mapModule || i.names.any fun n => n.text != getMapItemName

/-- A list type's item type. -/
def File.listItem? (file : File) (type : String) : Option String :=
  match file.typeNamed? type with
  | some { body := .list item _, .. } => some item.text
  | _ => none

theorem File.listItem_some {file : File} {type itemType : String}
    (h : file.listItem? type = some itemType) :
    ∃ declaration item nonEmpty, file.typeNamed? type = some declaration ∧
      declaration.body = .list item nonEmpty ∧ item.text = itemType := by
  cases named : file.typeNamed? type with
  | none => simp [File.listItem?, named] at h
  | some declaration =>
    obtain ⟨name, body, constraint, unordered, mapItems⟩ := declaration
    cases body <;> simp [File.listItem?, named] at h
    rename_i item nonEmpty
    exact ⟨_, item, nonEmpty, rfl, rfl, h⟩

/-- The append call returns the old items in order, followed by the new item. -/
def appendItem (items : List α) (item : α) : List α :=
  items ++ [item]

theorem appendItem_nonempty (items : List α) (item : α) : appendItem items item ≠ [] := by
  simp [appendItem]

end Buttermilk
