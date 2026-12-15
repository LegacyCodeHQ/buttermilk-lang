import Buttermilk.File
import Buttermilk.Error
import Buttermilk.Valid

/-!
# Checking a file

Which declarations the language accepts (notebook: reference/types): T1 and T3.
-/

namespace Buttermilk


/-- The T3 error for a name, if it breaks the rule: at the name, naming what is
wrong. -/
def typeNameError? (name : String) (position : Position) : Option Error :=
  match name.toList with
  | [] => some {
      id := .T3
      message := "a type name must not be empty"
      position
      found := .text name
      fix := "a name starting with A–Z" }
  | first :: rest =>
    if !first.isUpper then some {
      id := .T3
      message := "a type name must start with an uppercase letter"
      position
      found := .within first name
      fix := "a name starting with A–Z" }
    else
      match rest.find? (fun c => !c.isAlphanum) with
      | some c => some {
          id := .T3
          message := s!"`{c}` is not an ASCII letter or digit"
          position
          found := .within c name
          fix := "a name with only ASCII letters and digits" }
      | none => none

-- #region check
/-- The errors in one declaration: T1 for its representation first, then T3 for its
name. A representation the language does not know is the more serious error. -/
def checkDecl (decl : TypeDecl) : List Error :=
  let nameErrors : List Error := (typeNameError? decl.name decl.namePosition).toList
  let representationErrors : List Error :=
    match Primitive.ofName? decl.representation with
    | some _ => []
    | none => [{
      id := .T1
      message := "a type must be stored as a primitive"
      position := decl.representationPosition
      found := .text decl.representation
      fix := "u8" }]
  representationErrors ++ nameErrors

/-- The errors in a file: declaration by declaration, in the order they are written,
and within each, T1 before T3. None means it is accepted. -/
def check (file : File) : List Error :=
  file.decls.flatMap checkDecl
-- #endregion check

-- #region check-correct
/-- `Char.isUpper` is the specification's uppercase ASCII letter. -/
theorem isUpper_iff (c : Char) : c.isUpper = true ↔ IsAsciiUpper c := by
  simp [Char.isUpper, IsAsciiUpper, Char.le_def]

/-- `Char.isAlphanum` is the specification's ASCII letter or digit. -/
theorem isAlphanum_iff (c : Char) : c.isAlphanum = true ↔ IsAsciiLetterOrDigit c := by
  simp [Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit,
    IsAsciiLetterOrDigit, Char.le_def, or_assoc]

/-- The checker finds no T3 error in a name exactly when the name is valid. -/
theorem typeNameError?_eq_none_iff (name : String) (position : Position) :
    typeNameError? name position = none ↔ ValidTypeName name := by
  unfold typeNameError? ValidTypeName
  split
  · rename_i h; simp [h]
  · rename_i first rest h
    simp only [h, List.cons.injEq]
    by_cases hu : first.isUpper = true
    · have hv : IsAsciiUpper first := (isUpper_iff first).mp hu
      simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i c hc
        simp only [reduceCtorEq, false_iff]
        rintro ⟨_, _, ⟨rfl, rfl⟩, _, hall⟩
        have hbad := List.find?_some hc
        have := (isAlphanum_iff c).mpr (hall c (List.mem_of_find?_eq_some hc))
        simp [this] at hbad
      · rename_i hn
        simp only [true_iff]
        refine ⟨first, rest, ⟨rfl, rfl⟩, hv, fun c hc => ?_⟩
        have := List.find?_eq_none.mp hn c hc
        exact (isAlphanum_iff c).mp (by simpa using this)
    · have hv : ¬ IsAsciiUpper first := fun h' => hu ((isUpper_iff first).mpr h')
      simp only [hu, Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨_, _, ⟨rfl, rfl⟩, h', _⟩
      exact hv h'

/-- The word names a primitive exactly when it is `u8`, the only primitive so far. -/
theorem ofName?_isSome_iff (word : String) :
    (Primitive.ofName? word).isSome ↔ word = "u8" := by
  unfold Primitive.ofName?
  split <;> simp_all

/-- The checker finds no error in a declaration exactly when it is valid. -/
theorem checkDecl_eq_nil_iff (decl : TypeDecl) : checkDecl decl = [] ↔ ValidDecl decl := by
  unfold checkDecl ValidDecl
  rw [← typeNameError?_eq_none_iff decl.name decl.namePosition, ← ofName?_isSome_iff]
  cases typeNameError? decl.name decl.namePosition <;>
    cases Primitive.ofName? decl.representation <;> simp

-- #region check-eq-nil-iff
/-- The checker accepts a file exactly when it is valid: it reports no error for a
valid file, and at least one for every file that is not. -/
theorem check_eq_nil_iff (file : File) : check file = [] ↔ Valid file := by
  simp [check, Valid, List.flatMap_eq_nil_iff, checkDecl_eq_nil_iff]
-- #endregion check-eq-nil-iff
-- #endregion check-correct

end Buttermilk
