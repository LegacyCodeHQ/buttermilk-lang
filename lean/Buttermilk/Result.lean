/-!
# Results

What a value is once it is evaluated (notebook: targets/typescript).
-/

namespace Buttermilk

/-- What a value is. -/
inductive Result where
  /-- A number. -/
  | number (n : Int)
  /-- Text. -/
  | text (s : String)
  /-- Named parts, in order. -/
  | parts (fields : List (String × Result))
  /-- A tag and its parts, in order. -/
  | tag (name : String) (fields : List (String × Result))
  /-- A list's items, in order. -/
  | list (items : List Result)
  deriving Repr, Inhabited

/-- A range value stores its two endpoints using the ordinary field projection. -/
def rangeResult (start upper : Int) : Result :=
  .parts [("start", .number start), ("end", .number upper)]

end Buttermilk
