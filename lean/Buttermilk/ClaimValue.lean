import Buttermilk.Eval

/-!
# What a claim's sides and conditions are

A claim compares two expressions (notebook: reference/verification, Contracts as
expressions). This module gives each side a value in an environment, and each
condition a truth when its comparisons have an answer.
-/

namespace Buttermilk.Verification

/-- What one side of a claim is: an integer, or any other value. -/
inductive ClaimValue
  | int (n : Int)
  | other (r : Result)
  deriving DecidableEq, Repr

/-- A result as a side of a claim: a number is its integer. -/
def ClaimValue.ofResult : Result → ClaimValue
  | .number n => .int n
  | r => .other r

/-- How long the evaluator may run the function, or a call in a claim. -/
def claimFuel : Nat := 10000

/-- A side's value as a result: an integer is a number. -/
def ClaimValue.toResult : ClaimValue → Result
  | .int n => .number n
  | .other r => r

mutual
/-- One side of a claim, in an environment that binds the parameters and `result`.
Arithmetic is mathematical. A call runs as it runs anywhere. A name that nothing
binds is a tag; a tag or a record written with parts has the parts' values. -/
def claimValue (file : File) (env : List (String × Result)) : Value → Option ClaimValue
  | .number text _ => text.toInt?.map .int
  | .decimal text _ => some (.other (.decimal (decimalBits text)))
  | .text text _ => some (.other (.text text))
  | .path head parts =>
    match env.lookup head.text with
    | some r => (r.project parts).map .ofResult
    | none => if parts.isEmpty then some (.other (.tag head.text [])) else none
  | .binary op left right =>
    match claimValue file env left, claimValue file env right with
    | some (.int a), some (.int b) =>
      match op.op with
      | .plus => some (.int (a + b))
      | .minus => some (.int (a - b))
      | .times => some (.int (a * b))
      | .divide => (integerQuotient a b).map .int
      | _ => none
    | _, _ => none
  | .call fn args => (evalSourceValue file true claimFuel env (.call fn args) "").map .ofResult
  | .tag tag fields => (claimFields file env fields).map fun rs => .other (.tag tag.text rs)
  | .parts fields _ => (claimFields file env fields).map fun rs => .other (.parts rs)
  | .list [] _ => some (.other (.list []))
  | _ => none
termination_by v => sizeOf v

/-- The values of a tag's or a record's parts, in order. -/
def claimFields (file : File) (env : List (String × Result)) : List (Name × Value) → Option (List (String × Result))
  | [] => some []
  | (name, v) :: rest =>
    match claimValue file env v, claimFields file env rest with
    | some a, some rs => some ((name.text, a.toResult) :: rs)
    | _, _ => none
termination_by fields => sizeOf fields
end

/-- Whether two values that are no integers are the same as a claim reads them. A choice
named alone is that choice whatever its parts hold: `result == late` is true of
`late(days = 2)`. A value of a choice with parts always has them, so one without them is
the name alone. -/
def sameValue : Result → Result → Bool
  | .tag a [], .tag b _ | .tag a _, .tag b [] => a == b
  | a, b => decide (a = b)

/-- Whether two sides compare as the claim says: integers in any order, other
values only as equal or not. Sides that do not compare have no answer. -/
def compareClaim (comparison : Comparison) : ClaimValue → ClaimValue → Option Bool
  | .int a, .int b =>
    some <| match comparison with
    | .gt => decide (a > b) | .ge => decide (a ≥ b) | .lt => decide (a < b)
    | .le => decide (a ≤ b) | .eq => decide (a = b) | .ne => decide (a ≠ b)
  | .other a, .other b =>
    match comparison with
    | .eq => some (sameValue a b) | .ne => some (!sameValue a b) | _ => none
  | _, _ => none

@[simp] theorem sameValue_text (a b : String) : sameValue (.text a) (.text b) = decide (a = b) := by
  simp [sameValue]

@[simp] theorem sameValue_parts (a b : List (String × Result)) : sameValue (.parts a) (.parts b) = decide (a = b) := by
  simp [sameValue]

@[simp] theorem sameValue_named (a b : String) (fields : List (String × Result)) :
    sameValue (.tag a fields) (.tag b []) = decide (a = b) := by
  cases fields <;> simp [sameValue, Bool.beq_eq_decide_eq]

@[simp] theorem sameValue_name (a b : String) (fields : List (String × Result)) :
    sameValue (.tag a []) (.tag b fields) = decide (a = b) := by
  simp [sameValue, Bool.beq_eq_decide_eq]

/-- Two choices with parts are the same with the same parts. -/
theorem sameValue_tag {a b : String} {xs ys : List (String × Result)} (both : xs = [] ↔ ys = []) :
    sameValue (.tag a xs) (.tag b ys) = decide (Result.tag a xs = .tag b ys) := by
  cases xs <;> cases ys <;> simp_all [sameValue, Bool.beq_eq_decide_eq]

/-- Different choices are different values. -/
@[simp] theorem sameValue_apart {a b : String} (apart : a ≠ b) (xs ys : List (String × Result)) :
    sameValue (.tag a xs) (.tag b ys) = false := by
  cases xs <;> cases ys <;> simp [sameValue, apart]

@[simp] theorem sameValue_refl (r : Result) : sameValue r r = true := by
  cases r with
  | tag a fields => rw [sameValue_tag Iff.rfl]; simp
  | _ => simp [sameValue]

/-- Whether a condition holds in an environment, when each of its comparisons has
an answer. -/
def conditionValue (file : File) (env : List (String × Result)) : Condition → Option Bool
  | .compare l c r =>
    match claimValue file env l, claimValue file env r with
    | some a, some b => compareClaim c a b
    | _, _ => none
  | .both a b =>
    match conditionValue file env a, conditionValue file env b with
    | some x, some y => some (x && y)
    | _, _ => none
  | .either a b =>
    match conditionValue file env a, conditionValue file env b with
    | some x, some y => some (x || y)
    | _, _ => none

/-- Whether a claim holds in an environment: where its `when` condition holds, or it
has none, what it guarantees holds. A comparison without an answer fails it, even in
a condition, so no input escapes the guarantee because a side has no value. -/
def expressionTrue (file : File) (env : List (String × Result)) (c : Claim) : Bool :=
  match c.given.map (conditionValue file env) with
  | some (some false) => conditionValue file env c.holds |>.isSome
  | some none => false
  | _ => conditionValue file env c.holds == some true

end Buttermilk.Verification
