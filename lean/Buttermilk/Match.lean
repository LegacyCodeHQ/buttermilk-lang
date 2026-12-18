import Buttermilk.Type
import Init.Data.List.Find
import Init.Data.List.Perm

/-!
# Match

An exhaustive match has each declared tag once. Selecting an arm and looking up
its parts both use that tag. Only the selected arm runs, with the effects of
its enclosing function. See the notebook's match rules MA2, MA3, and MA6.
-/

namespace Buttermilk.Match

/-- The arm tags are the choice tags in any order. -/
def Exhaustive (choices : List ChoiceDecl) (tags : List Name) : Prop :=
  (tags.map (·.text)).Perm (choices.map (·.tag.text))

instance (choices : List ChoiceDecl) (tags : List Name) : Decidable (Exhaustive choices tags) :=
  List.decidablePerm _ _

/-- Look up a choice by its declared tag. -/
abbrev choiceFor (choices : List ChoiceDecl) (tag : String) : Option ChoiceDecl :=
  choices.find? (·.tag.text == tag)

/-- The parts that the selected choice makes available. -/
def partsFor (choices : List ChoiceDecl) (tag : String) : Option (List PartDecl) :=
  (choiceFor choices tag).map (·.parts)

/-- Find the arm for a tag, keeping its source location and body. -/
def select (arms : List (Name × α)) (tag : String) : Option (Name × α) :=
  arms.find? (fun arm => arm.1.text == tag)

/-- Run the selected arm. A tag with no arm leaves the effects untouched. -/
def run [Monad m] (arms : List (Name × m α)) (tag : String) : m (Option α) :=
  match select arms tag with
  | some (_, action) => some <$> action
  | none => pure none

/-- Selecting an arm runs just that arm's action. -/
theorem run_selected [Monad m] (arms : List (Name × m α)) (tag : String)
    (arm : Name × m α) (selected : select arms tag = some arm) :
    run arms tag = some <$> arm.2 := by
  simp [run, selected]

/-- Every declared tag has an arm in an exhaustive match, and every arm names
a declared tag. -/
theorem exhaustive_mem {choices : List ChoiceDecl} {tags : List Name}
    (exhaustive : Exhaustive choices tags) (tag : String) :
    tag ∈ tags.map (·.text) ↔ tag ∈ choices.map (·.tag.text) :=
  exhaustive.mem_iff

/-- An exhaustive match of distinctly tagged choices has no duplicate arms. -/
theorem exhaustive_nodup {choices : List ChoiceDecl} {tags : List Name}
    (exhaustive : Exhaustive choices tags) (distinct : (choices.map (·.tag.text)).Nodup) :
    (tags.map (·.text)).Nodup :=
  exhaustive.symm.nodup distinct

/-- In an exhaustive match of distinctly tagged choices, each declared tag
occurs exactly once. -/
theorem exhaustive_exactly_one {choices : List ChoiceDecl} {tags : List Name}
    (exhaustive : Exhaustive choices tags) (distinct : (choices.map (·.tag.text)).Nodup)
    {tag : String} (declared : tag ∈ choices.map (·.tag.text)) :
    (tags.map (·.text)).count tag = 1 :=
  (exhaustive_nodup exhaustive distinct).count_of_mem ((exhaustive_mem exhaustive tag).mpr declared)

/-- The selected arm exists exactly for the tags listed in the arms. -/
theorem select_isSome (arms : List (Name × α)) (tag : String) :
    (select arms tag).isSome ↔ tag ∈ arms.map (fun arm => arm.1.text) := by
  simp [select, List.find?_isSome, List.mem_map]

/-- A choice has parts available exactly when that tag is declared. -/
theorem partsFor_isSome (choices : List ChoiceDecl) (tag : String) :
    (partsFor choices tag).isSome ↔ tag ∈ choices.map (·.tag.text) := by
  simp [partsFor, List.find?_isSome, List.mem_map]

/-- In an exhaustive match, looking up a choice's parts and selecting an arm
accept the same tags. -/
theorem select_iff_partsFor (choices : List ChoiceDecl) (arms : List (Name × α))
    (exhaustive : Exhaustive choices (arms.map Prod.fst)) (tag : String) :
    (select arms tag).isSome ↔ (partsFor choices tag).isSome := by
  rw [select_isSome, partsFor_isSome]
  simpa [List.map_map, Function.comp_def] using exhaustive_mem exhaustive tag

end Buttermilk.Match
