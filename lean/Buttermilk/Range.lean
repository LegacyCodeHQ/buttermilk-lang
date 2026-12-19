import Buttermilk.File

/-!
# Half-open ranges

The endpoints use one named signed integer type. The start may equal the end.
A literal pair lets the checker decide whether the endpoints are in order.
-/

namespace Buttermilk

/-- Range endpoints use a named type stored as a signed integer. -/
def rangeItemOK (file : File) (item : String) : Bool :=
  match file.typeNamed? item with
  | some { body := .stored r, .. } => r.text == "int" || r.text == "long"
  | _ => false

/-- The endpoint type associated with a range. -/
def File.rangeItem? (file : File) (type : String) : Option String :=
  match file.typeNamed? type with
  | some { body := .range item, .. } => some item.text
  | _ => none

/-- Whether the endpoints are ordered for a pair of literal endpoints. -/
def literalRangeOrder : Value → Value → Option Bool
  | .number a _, .number b _ => some (decide (a.toInt! ≤ b.toInt!))
  | _, _ => none

end Buttermilk
