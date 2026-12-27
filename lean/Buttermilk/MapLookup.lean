import Buttermilk.Sets
import Buttermilk.MatchPart

/-! Map operations read and change entries by key. Internal entries carry
a key and a value. Their sequence gives no source-level order. -/

namespace Buttermilk

def mapModule : String := "std.maps"
def getMapItemName : String := "getItem"
def replaceMapItemName : String := "replaceItem"
def removeMapItemName : String := "removeItem"
def mapRemovalMarker : String := "#map removal"
def mapLookupMarker : String := "#map lookup"

def isMapExport (name : String) : Bool :=
  name == getMapItemName || name == addItemName || name == replaceMapItemName || name == removeMapItemName

def importsMapAddition (imports : List Import) : Bool :=
  imports.any fun i => i.module == mapModule && i.names.any (·.text == addItemName)

def importsMapLookup (imports : List Import) : Bool :=
  imports.any fun i => i.module == mapModule && i.names.any (·.text == getMapItemName)

def importsMapReplacement (imports : List Import) : Bool :=
  imports.any fun i => i.module == mapModule && i.names.any (·.text == replaceMapItemName)

def importsMapRemoval (imports : List Import) : Bool :=
  imports.any fun i => i.module == mapModule && i.names.any (·.text == removeMapItemName)

/-- A key expression that can be identified again without evaluating a call. -/
inductive MapKey where
  | path (head : String) (parts : List String)
  | literal (value : Sum String Int)
  deriving BEq

def MapKey.identify : Value → Option MapKey
  | .path head parts => some (.path head.text (parts.map (·.text)))
  | value => (setLiteralKey value).map .literal

def MapKey.usesRoot (key : MapKey) (name : String) : Bool :=
  match key with
  | .path head _ => head == name
  | .literal _ => false

def File.isMapType (file : File) (type : String) : Bool :=
  (file.typeNamed? type).any (·.mapItems.isSome)

def mapKeyPart : Name := ⟨"key", ⟨0, 0⟩⟩
def mapValuePart : Name := ⟨"value", ⟨0, 0⟩⟩

def mapLookupMissing : Name := ⟨"missing", ⟨0, 0⟩⟩
def mapLookupFound : Name := ⟨"found", ⟨0, 0⟩⟩

def mapLookupState (name value : Name) : Decl :=
  .type { name, body := .choices [
    { tag := mapLookupMissing, parts := [] },
    { tag := mapLookupFound, parts := [⟨mapValuePart, value⟩] }] }

def mapEntry (name key value : Name) : Decl :=
  .type { name, body := .parts [⟨mapKeyPart, key⟩, ⟨mapValuePart, value⟩] }

private def prepareMapType (taken : List String) (t : TypeDecl) :
    List String × TypeDecl × List Decl :=
  match t.mapItems with
  | some (key, value) =>
    let entry := matchedName taken ⟨t.name.text ++ "Entry", ⟨0, 0⟩⟩ []
    (entry.text :: taken, { t with body := .list entry false }, [mapEntry entry key value])
  | none => (taken, t, [])

private def prepareMapDecl (taken : List String) (decl : Decl) : List String × List Decl :=
  match decl with
  | .type t =>
    let (taken, type, entries) := prepareMapType taken t
    (taken, .type type :: entries)
  | .platform p =>
    let (taken, items, entries) := p.items.foldl (fun (names, items, entries) item =>
      match item with
      | .type direction t =>
        let (names, type, generated) := prepareMapType names t
        (names, .type direction type :: items, generated ++ entries)
      | .op _ => (names, item :: items, entries)) (taken, [], [])
    (taken, .platform { p with items := items.reverse } :: entries.reverse)
  | _ => (taken, [decl])

/-- Give each map a private entry type for the checked representation. -/
def prepareMaps (file : File) (decls : List (Decl × List Import)) :
    List (Decl × List Import) :=
  let (_, result) := decls.foldl (fun (taken, out) (decl, imports) =>
    let (taken, prepared) := prepareMapDecl taken decl
    (taken, (prepared.map (·, imports)).reverse ++ out)) (file.types.map (·.name.text), [])
  result.reverse

def mapLiteralKey : Value → Option (Sum String Int)
  | .parts fields _ =>
    (fields.find? (·.1.text == mapKeyPart.text)).bind fun (_, value) => setLiteralKey value
  | _ => none

def distinctMapKeys (entries : List Value) : Bool :=
  let keys := entries.filterMap mapLiteralKey
  keys.length == entries.length && keys.eraseDups.length == keys.length

def TypeDecl.collectionLiteralOK (t : TypeDecl) (items : List Value) : Bool :=
  if t.mapItems.isSome then distinctMapKeys items else !t.isSet || distinctSetLiterals items

end Buttermilk
