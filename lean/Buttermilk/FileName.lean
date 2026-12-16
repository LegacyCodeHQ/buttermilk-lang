import Buttermilk.Check

/-!
# File names

A file's name is snake_case, as Rust, Python and Go name theirs, so that every
target can use it as it is (notebook: reference/files). The rule is on the stem,
the name without `.bm`: N1.
-/

namespace Buttermilk

-- #region valid-file-name
/-- N1: a file name's stem starts with a lowercase ASCII letter, then has only
lowercase ASCII letters, digits and `_`. -/
def ValidFileName (stem : String) : Prop :=
  ∃ first rest, stem.toList = first :: rest ∧ IsAsciiLower first ∧
    ∀ c ∈ rest, IsAsciiLower c ∨ IsDigit c ∨ c = '_'
-- #endregion valid-file-name

-- #region file-name-errors
/-- A character a snake_case name may have after its first. -/
def isSnakeChar (c : Char) : Bool := c.isLower || isDigit c || c == '_'

/-- Whether a stem is snake_case. -/
def isSnakeCase (stem : String) : Bool :=
  match stem.toList with
  | [] => false
  | first :: rest => first.isLower && rest.all isSnakeChar

/-- The stem in snake_case, as a suggestion: `myPoints` and `my-points` become
`my_points`. -/
def toSnakeCase (stem : String) : String :=
  let rec go : Bool → List Char → List Char
    | _, [] => []
    | atStart, c :: cs =>
      if c.isUpper then
        (if atStart then [c.toLower] else ['_', c.toLower]) ++ go false cs
      else if c == '-' || c == ' ' then '_' :: go true cs
      else c :: go (c == '_') cs
  String.ofList (go true stem.toList)

/-- N1, when the stem breaks the rule. It suggests the snake_case name when there is
one, and states the rule when there is not, such as for a stem starting with a
digit. -/
def fileNameErrors (stem : String) : List Error :=
  if isSnakeCase stem then []
  else
    let suggestion := toSnakeCase stem
    [{ id := .N1
       message := s!"file name `{stem}.bm` is not snake_case"
       position := ⟨1, 1⟩
       found := .text s!"{stem}.bm"
       fix := if isSnakeCase suggestion then s!"rename it to `{suggestion}.bm`"
         else "rename it to start with a–z, then only a–z, 0–9 and `_`" }]
-- #endregion file-name-errors

-- #region file-name-proof
/-- `isSnakeCase` is the specification's file name rule. -/
theorem isSnakeCase_iff (stem : String) : isSnakeCase stem = true ↔ ValidFileName stem := by
  have hchar : ∀ c, isSnakeChar c = true ↔ IsAsciiLower c ∨ IsDigit c ∨ c = '_' := by
    intro c
    simp only [isSnakeChar, Bool.or_eq_true, beq_iff_eq, isLower_iff]
    simp [isDigit, IsDigit, or_assoc]
  unfold isSnakeCase ValidFileName
  split
  · rename_i h; simp [h]
  · rename_i first rest h
    simp only [h, List.cons.injEq, Bool.and_eq_true, List.all_eq_true]
    constructor
    · rintro ⟨hl, hall⟩
      exact ⟨first, rest, ⟨rfl, rfl⟩, (isLower_iff first).mp hl,
        fun c hc => (hchar c).mp (hall c hc)⟩
    · rintro ⟨_, _, ⟨rfl, rfl⟩, hl, hall⟩
      exact ⟨(isLower_iff _).mpr hl, fun c hc => (hchar c).mpr (hall c hc)⟩

/-- The checker finds no N1 error exactly when the file name is snake_case. -/
theorem fileNameErrors_eq_nil_iff (stem : String) :
    fileNameErrors stem = [] ↔ ValidFileName stem := by
  rw [← isSnakeCase_iff]
  unfold fileNameErrors
  split <;> simp_all
-- #endregion file-name-proof

end Buttermilk
