import Buttermilk.File

/-!
# Valid files

What the language accepts, stated as the rules in the notebook (reference/types
and reference/values), apart from how the checker computes it. `check_eq_nil_iff` in
`Buttermilk/Check.lean` proves the checker accepts exactly these files.
-/

namespace Buttermilk

-- #region valid
/-- An uppercase ASCII letter, `A` to `Z`. -/
def IsAsciiUpper (c : Char) : Prop := 'A' ≤ c ∧ c ≤ 'Z'

/-- A lowercase ASCII letter, `a` to `z`. -/
def IsAsciiLower (c : Char) : Prop := 'a' ≤ c ∧ c ≤ 'z'

/-- An ASCII letter or digit: `A` to `Z`, `a` to `z`, or `0` to `9`. -/
def IsAsciiLetterOrDigit (c : Char) : Prop :=
  ('A' ≤ c ∧ c ≤ 'Z') ∨ ('a' ≤ c ∧ c ≤ 'z') ∨ ('0' ≤ c ∧ c ≤ '9')

/-- T3: a type name starts with an uppercase ASCII letter, then has only ASCII
letters and digits. -/
def ValidTypeName (name : String) : Prop :=
  ∃ first rest, name.toList = first :: rest ∧
    IsAsciiUpper first ∧ ∀ c ∈ rest, IsAsciiLetterOrDigit c

/-- V1, T6 and T7: a value, part or tag name starts with a lowercase ASCII letter,
then has only ASCII letters and digits. -/
def ValidLowerName (name : String) : Prop :=
  ∃ first rest, name.toList = first :: rest ∧
    IsAsciiLower first ∧ ∀ c ∈ rest, IsAsciiLetterOrDigit c

/-- A word that names a primitive: `u8`, the only primitive so far. -/
def IsPrimitive (word : String) : Prop := word = "u8"

/-- One part of a type: a valid name (T6), and a type that is no primitive (T2) and
is declared in the file (T10). -/
def ValidPart (file : File) (part : PartDecl) : Prop :=
  ValidLowerName part.name.text ∧ ¬ IsPrimitive part.type.text ∧
    (file.typeNamed? part.type.text).isSome

/-- The parts of a type, or of one of its choices: each valid, and no two with the
same name (T5). -/
def ValidParts (file : File) (parts : List PartDecl) : Prop :=
  (∀ part ∈ parts, ValidPart file part) ∧ (parts.map (·.name.text)).Nodup

/-- What a type is stored as: a primitive (T1); valid parts; or at least two choices
(T11), each with a valid tag (T7) and valid parts, and no two with the same tag
(T8). -/
def ValidBody (file : File) : TypeBody → Prop
  | .stored representation => IsPrimitive representation.text
  | .parts parts => ValidParts file parts
  | .choices choices =>
    2 ≤ choices.length ∧ (choices.map (·.tag.text)).Nodup ∧
      ∀ choice ∈ choices, ValidLowerName choice.tag.text ∧ ValidParts file choice.parts

/-- T9: the types that have at least one value that can be written. A type stored as
a primitive has one; a type with parts has one when every part's type does; a type
with choices has one when every part of some choice does. -/
inductive Writable (file : File) : String → Prop where
  | stored {name : String} {t : TypeDecl} {representation : Name} :
      file.typeNamed? name = some t → t.body = .stored representation → Writable file name
  | parts {name : String} {t : TypeDecl} {parts : List PartDecl} :
      file.typeNamed? name = some t → t.body = .parts parts →
      (∀ part ∈ parts, Writable file part.type.text) → Writable file name
  | choice {name : String} {t : TypeDecl} {choices : List ChoiceDecl} {choice : ChoiceDecl} :
      file.typeNamed? name = some t → t.body = .choices choices → choice ∈ choices →
      (∀ part ∈ choice.parts, Writable file part.type.text) → Writable file name

/-- A type declaration: a valid name (T3) and a valid body. -/
def ValidTypeDecl (file : File) (t : TypeDecl) : Prop :=
  ValidTypeName t.name.text ∧ ValidBody file t.body

/-- A number literal: one or more ASCII digits. -/
def IsNumeral (text : String) : Prop :=
  text.toList ≠ [] ∧ ∀ c ∈ text.toList, '0' ≤ c ∧ c ≤ '9'

mutual
/-- V3 and V5: the value fits the type of this name. A number fits a type stored as
`u8` when it is at most 255; parts fit a type with parts when they are its parts, in
order, each fitting its type; a tag fits a type with choices when it is one of its
tags, with that choice's parts, in order, each fitting its type. -/
inductive Fits (file : File) : Value → String → Prop where
  | number {text : String} {position : Position} {name : String} {t : TypeDecl}
      {representation : Name} :
      file.typeNamed? name = some t → t.body = .stored representation →
      IsPrimitive representation.text → IsNumeral text → text.toNat! ≤ 255 →
      Fits file (.number text position) name
  | parts {fields : List (Name × Value)} {position : Position} {name : String} {t : TypeDecl}
      {parts : List PartDecl} :
      file.typeNamed? name = some t → t.body = .parts parts → FitsParts file fields parts →
      Fits file (.parts fields position) name
  | tag {tag : Name} {fields : List (Name × Value)} {name : String} {t : TypeDecl}
      {choices : List ChoiceDecl} {choice : ChoiceDecl} :
      file.typeNamed? name = some t → t.body = .choices choices →
      choices.find? (·.tag.text == tag.text) = some choice → FitsParts file fields choice.parts →
      Fits file (.tag tag fields) name

/-- The parts given are the parts declared, in order, each fitting its type. -/
inductive FitsParts (file : File) : List (Name × Value) → List PartDecl → Prop where
  | nil : FitsParts file [] []
  | cons {name : Name} {value : Value} {fields : List (Name × Value)} {part : PartDecl}
      {parts : List PartDecl} :
      name.text = part.name.text → Fits file value part.type.text →
      FitsParts file fields parts → FitsParts file ((name, value) :: fields) (part :: parts)
end

/-- A value declaration: a valid name (V1), a type that is no primitive (T2) and is
declared (V4), and a value that fits it (V3, V5). -/
def ValidValueDecl (file : File) (v : ValueDecl) : Prop :=
  ValidLowerName v.name.text ∧ ¬ IsPrimitive v.type.text ∧
    (file.typeNamed? v.type.text).isSome ∧ Fits file v.value v.type.text

/-- A file is valid when every type declaration is (T1–T3, T5–T8, T10, T11), every
type has a value that can be written (T9), no two types share a name (T4), every
value declaration is valid (V1, V3–V5), and no two values share a name (V2). Names
are compared exactly, so `Celsius` and `CELSIUS` differ. -/
def Valid (file : File) : Prop :=
  (∀ t ∈ file.types, ValidTypeDecl file t) ∧
    (∀ t ∈ file.types, Writable file t.name.text) ∧
    (file.types.map (·.name.text)).Nodup ∧
    (∀ v ∈ file.values, ValidValueDecl file v) ∧
    (file.values.map (·.name.text)).Nodup
-- #endregion valid

end Buttermilk
