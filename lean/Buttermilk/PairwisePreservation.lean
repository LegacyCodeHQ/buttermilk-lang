import Buttermilk.Eval

/-! A compatible list remains compatible through a sublist update or a
checked append. The relation compares earlier rows with later rows. -/

namespace Buttermilk.PairwisePreservation

variable {α : Type} {compatible : α → α → Prop}

theorem remove_preserves {before after : List α}
    (valid : before.Pairwise compatible) (removed : after.Sublist before) :
    after.Pairwise compatible :=
  valid.sublist removed

theorem append_preserves {before : List α} {row : α}
    (valid : before.Pairwise compatible) (allowed : ∀ old ∈ before, compatible old row) :
    (before ++ [row]).Pairwise compatible := by
  rw [List.pairwise_append]
  exact ⟨valid, by simp, by simpa using allowed⟩

end Buttermilk.PairwisePreservation
