import Buttermilk.File

/-! A set is a finite collection with membership independent of order. Its
internal sequence is shared with lists, but it exposes no position. -/

namespace Buttermilk

def setModule : String := "std.sets"
def removeSetItemName : String := "removeItem"
def insertSetItemName : String := "insertItem"
def insertionMarker : String := "#set insertion"

def isSetExport (name : String) : Bool :=
  name == removeSetItemName || name == insertSetItemName

def importsSetInsertion (imports : List Import) : Bool :=
  imports.any fun i => i.module == setModule && i.names.any (·.text == insertSetItemName)

def importsSetRemoval (imports : List Import) : Bool :=
  imports.any fun i => i.module == setModule && i.names.any (·.text == removeSetItemName)

def File.isSetType (file : File) (type : String) : Bool :=
  (file.typeNamed? type).any (·.isSet)

def File.setItemOK (file : File) (item : String) : Bool :=
  ["string", "int", "long"].contains (file.storedPrimitive item)

def setLiteralKey : Value → Option (Sum String Int)
  | .text text _ => some (.inl text)
  | .number digits _ => digits.toInt?.map Sum.inr
  | _ => none

/-- Initializers use scalar literals, whose equality is known at checking. -/
def distinctSetLiterals (items : List Value) : Bool :=
  let keys := items.filterMap setLiteralKey
  keys.length == items.length && keys.eraseDups.length == keys.length

def TypeDecl.collectionLiteralOK (t : TypeDecl) (items : List Value) : Bool :=
  !t.isSet || distinctSetLiterals items

end Buttermilk
