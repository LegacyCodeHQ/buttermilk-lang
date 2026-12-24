/-!
# Results

What a value is once it is evaluated (notebook: targets/typescript).
-/

namespace Buttermilk

/-- What a value is. -/
inductive Result where
  /-- A number. -/
  | number (n : Int)
  | decimal (bits : UInt64)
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

mutual
/-- Only lookup keys identify the two zeros. The recorded call keeps its bits. -/
def Result.answerKey : Result → Result
  | .decimal bits => .decimal (if bits == 0x8000000000000000 then 0 else bits)
  | .parts fs => .parts (answerFields fs)
  | .tag name fs => .tag name (answerFields fs)
  | .list xs => .list (answerItems xs)
  | r => r

def Result.answerFields : List (String × Result) → List (String × Result)
  | [] => []
  | (n, v) :: fs => (n, v.answerKey) :: answerFields fs

def Result.answerItems : List Result → List Result
  | [] => []
  | v :: vs => v.answerKey :: answerItems vs
end

end Buttermilk
