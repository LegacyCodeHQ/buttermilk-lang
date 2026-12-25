import Buttermilk.Primitive
import Buttermilk.Position

/-!
# Type declarations

A type declaration as the parser reads it (notebook: reference/types). A type is
stored as one primitive, as named parts, or as one of several choices:

```
type Celsius: int
type Point: (x: Meters, y: Meters)
type Shape: circle(radius: Meters) | square(side: Meters)
```

Every name is kept as written, with where it starts; whether it is allowed is the
checker's to decide.
-/

namespace Buttermilk

-- #region name
/-- A word as written, and where it starts. -/
structure Name where
  text : String
  position : Position
  deriving DecidableEq, Repr
-- #endregion name

-- #region type-decl
/-- A part of a type, `x: Meters`: its name and its type. -/
structure PartDecl where
  name : Name
  type : Name
  deriving DecidableEq, Repr

/-- A choice of a type, `circle(radius: Meters)` or `end`: its tag and its parts,
none when the tag is written alone. -/
structure ChoiceDecl where
  tag : Name
  parts : List PartDecl
  deriving DecidableEq, Repr

/-- What a type is stored as. -/
inductive TypeBody where
  /-- One primitive: `int`. -/
  | stored (representation : Name)
  /-- Named parts: `(x: Meters, y: Meters)`. -/
  | parts (parts : List PartDecl)
  /-- One of several choices: `circle(radius: Meters) | square(side: Meters)`. -/
  | choices (choices : List ChoiceDecl)
  /-- A list of items of one type, `list<Name>`; one or more of them, `list<Name>+`
  (notebook: reference/lists). -/
  | list (item : Name) (nonEmpty : Bool)
  | range (item : Name)
  deriving DecidableEq, Repr

/-- Which way a platform type goes (notebook: reference/platform-types): in, made
by the framework; out, made by Buttermilk; or both. -/
inductive Direction where
  | «in»
  | out
  | inOut
  deriving DecidableEq, Repr

/-- How a direction is written: `in`, `out`, `in out`. -/
def Direction.name : Direction → String
  | .in => "in"
  | .out => "out"
  | .inOut => "in out"

/-- A type declaration, `type Name: body`, as written. A half-open range restricts an integer type’s value or a list type’s length.
Its endpoints are stored as written (notebook: reference/types). -/
structure TypeDecl where
  name : Name
  body : TypeBody
  limits : Option (Name × Name) := none
  /-- An unordered set, stored using the collection body. -/
  isSet : Bool := false
  /-- The key and value types of a map, when this collection is a map. -/
  mapItems : Option (Name × Name) := none
  deriving DecidableEq, Repr

/-- Whether a type's declared range admits a number; a type without one admits any. -/
def TypeDecl.admits (t : TypeDecl) (n : Int) : Bool :=
  match t.limits with
  | none => true
  | some (lo, hi) => decide (lo.text.toInt! ≤ n) && decide (n < hi.text.toInt!)
-- #endregion type-decl

end Buttermilk
