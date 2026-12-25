import Buttermilk.Result

/-! A fold visits a list in order, or a half-open range in ascending order.
The range cursor keeps only the next endpoint and the number remaining. -/

namespace Buttermilk

inductive ForCursor where
  | items (values : List Result)
  | range (next : Int) (remaining : Nat)

def ForCursor.ofResult : Result → Option ForCursor
  | .list values => some (.items values)
  | .parts [("start", .number start), ("end", .number upper)] =>
    if start ≤ upper then some (.range start (upper - start).toNat) else none
  | _ => none

def ForCursor.remaining : ForCursor → Nat
  | .items values => values.length
  | .range _ count => count

def ForCursor.advance : ForCursor → Option (Result × ForCursor)
  | .items [] | .range _ 0 => none
  | .items (item :: rest) => some (item, .items rest)
  | .range next (count + 1) => some (.number next, .range (next + 1) count)

theorem ForCursor.advance_remaining {source rest : ForCursor} {item : Result}
    (h : source.advance = some (item, rest)) : rest.remaining + 1 = source.remaining := by
  cases source with
  | items values =>
    cases values with
    | nil => simp [advance] at h
    | cons first rest =>
      simp [advance] at h
      obtain ⟨_, rfl⟩ := h
      simp [remaining]
  | range next count =>
    cases count with
    | zero => simp [advance] at h
    | succ count =>
      simp [advance] at h
      obtain ⟨_, rfl⟩ := h
      simp [remaining]

theorem ForCursor.advance_decreases {source rest : ForCursor} {item : Result}
    (h : source.advance = some (item, rest)) : rest.remaining < source.remaining := by
  have difference := ForCursor.advance_remaining h
  omega

theorem ForCursor.done_remaining {cursor : ForCursor} (done : cursor.advance = none) :
    cursor.remaining = 0 := by
  cases cursor with
  | items values => cases values <;> simp_all [advance, remaining]
  | range next count => cases count <;> simp_all [advance, remaining]

end Buttermilk
