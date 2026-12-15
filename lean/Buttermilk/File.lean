import Buttermilk.Type
import Buttermilk.Value

/-!
# Files

A file is its declarations, types and values, in the order they are written.
-/

namespace Buttermilk

-- #region file
/-- A top-level declaration. -/
inductive Decl where
  | type (decl : TypeDecl)
  | value (decl : ValueDecl)
  deriving Repr

/-- A Buttermilk file: its declarations, in order. -/
structure File where
  decls : List Decl
  deriving Repr

/-- The file's type declarations, in order. -/
def File.types (file : File) : List TypeDecl :=
  file.decls.filterMap fun | .type t => some t | .value _ => none

/-- The file's value declarations, in order. -/
def File.values (file : File) : List ValueDecl :=
  file.decls.filterMap fun | .value v => some v | .type _ => none

/-- The first type declared with this name, if any. -/
def File.typeNamed? (file : File) (name : String) : Option TypeDecl :=
  file.types.find? (·.name.text == name)
-- #endregion file

-- #region erase
mutual
/-- A value with each position replaced. -/
def Value.mapPositions (f : Position → Position) : Value → Value
  | .number text position => .number text (f position)
  | .parts fields position => .parts (Value.mapFields f fields) (f position)
  | .tag name fields => .tag ⟨name.text, f name.position⟩ (Value.mapFields f fields)

/-- Parts given with each position replaced. -/
def Value.mapFields (f : Position → Position) : List (Name × Value) → List (Name × Value)
  | [] => []
  | (name, value) :: fields =>
    (⟨name.text, f name.position⟩, Value.mapPositions f value) :: Value.mapFields f fields
end

/-- A name with its position replaced. -/
def Name.mapPosition (f : Position → Position) (name : Name) : Name := ⟨name.text, f name.position⟩

/-- A declaration with each position replaced. -/
def Decl.mapPositions (f : Position → Position) : Decl → Decl
  | .type t =>
    let part := fun (p : PartDecl) => ({ name := p.name.mapPosition f, type := p.type.mapPosition f } : PartDecl)
    .type { name := t.name.mapPosition f,
            body := match t.body with
              | .stored r => .stored (r.mapPosition f)
              | .parts ps => .parts (ps.map part)
              | .choices cs => .choices (cs.map fun c => { tag := c.tag.mapPosition f, parts := c.parts.map part }) }
  | .value v => .value { name := v.name.mapPosition f, type := v.type.mapPosition f,
                         value := v.value.mapPositions f }

/-- A file with each position replaced. -/
def File.mapPositions (f : Position → Position) (file : File) : File :=
  { decls := file.decls.map (Decl.mapPositions f) }

/-- What a file means, apart from positions: every position set to the same place.
Formatting moves text, so it changes positions and must change nothing else. -/
def File.erase (file : File) : File := file.mapPositions fun _ => ⟨0, 0⟩
-- #endregion erase

end Buttermilk
