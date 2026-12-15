import Buttermilk.Type

/-!
# Value declarations

A value declaration as the parser reads it (notebook: reference/values):

```
let room: Celsius = 25
let origin: Point = (x = 0, y = 0)
let s: Shape = circle(radius = 5)
```

A value is written with no type of its own; it takes its type from the declaration.
-/

namespace Buttermilk

-- #region value
/-- A value, as written. -/
inductive Value where
  /-- A number: `25`. -/
  | number (text : String) (position : Position)
  /-- Named parts, `(x = 0, y = 0)`, and where `(` is. -/
  | parts (parts : List (Name × Value)) (position : Position)
  /-- A tag, alone, `on`, or with its parts, `circle(radius = 5)`. -/
  | tag (tag : Name) (parts : List (Name × Value))
  deriving Repr

/-- Where a value starts. -/
def Value.position : Value → Position
  | .number _ position => position
  | .parts _ position => position
  | .tag name _ => name.position

/-- A value declaration, `let name: Type = value`, as written. -/
structure ValueDecl where
  name : Name
  type : Name
  value : Value
  deriving Repr
-- #endregion value

end Buttermilk
