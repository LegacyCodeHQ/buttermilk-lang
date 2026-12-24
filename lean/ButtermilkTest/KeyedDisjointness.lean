import Buttermilk.KeyedDisjointness

open Buttermilk.KeyedDisjointness

private def key (row : Nat × Nat) := row.1

-- Different payloads with the same key conflict across the lists.
example : ¬ Disjoint key key [(1, 10)] [(1, 20)] := by decide

-- Repeated keys in the same list are permitted.
example : Disjoint key key [(1, 10), (1, 20)] [(2, 10)] := by decide

-- A promoted key may be appended once only after all opposite copies are excluded.
example : Disjoint key key ([(1, 10)] ++ [(2, 40)])
    (dropKey key 2 [(2, 20), (2, 30), (3, 10)]) :=
  append_after_drop (by decide) (2, 40)

-- A replacement reuses a key from the original list with a changed payload.
example : Disjoint key key ([(1, 30)] ++ [(2, 40)]) [(3, 10)] :=
  have initial : Disjoint key key [(1, 30), (2, 20)] [(3, 10)] := by decide
  append_preserves (of_sublists initial (by decide) (List.Sublist.refl _))
    (absent_of_present initial (row := (2, 20)) (by decide))

private def transfer : Path String :=
  { left := ({} : Summary String).step (.add "promoted")
    right := ({} : Summary String).step (.erase "promoted") }

#guard transfer.check
#guard !({ transfer with right := {} } : Path String).check
#guard !({ transfer with right := ({} : Summary String).step (.erase "other") } : Path String).check

private def replacement : Path String :=
  { left := ({} : Summary String).step (.add "original")
    right := {}
    presentLeft := ["original"] }

#guard replacement.check
#guard !({ replacement with presentLeft := [] } : Path String).check

-- Removing a key and then appending it again does not certify its absence.
#guard !({ transfer with right := transfer.right.step (.add "promoted") } : Path String).check

private def moveAndPromote : Path String :=
  { left := (replacement.left.step (.erase "original")).step (.add "original") |>.step (.add "promoted")
    right := transfer.right
    presentLeft := ["original"] }

#guard moveAndPromote.check
#guard !({ moveAndPromote with right := {} } : Path String).check
