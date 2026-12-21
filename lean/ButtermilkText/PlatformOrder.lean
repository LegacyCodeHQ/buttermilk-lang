import ButtermilkText.Grammar
import ButtermilkText.SyntaxEq

/-!
# The order of a platform's members

The formatter writes a platform's members in groups (notebook:
reference/formatting, F7): `in` types, `out` types, `in out` types, then functions
with no clause, functions that only assume, functions that only promise, and
functions that do both. Within a group, members keep the order they were written in.

`File.grouped` is that order on a file's syntax; `groupPlatforms` is it on the
tokens the formatter writes.
-/

namespace ButtermilkText

open Buttermilk

-- #region order
/-- The groups, in the order they are written. -/
def memberGroups : List Nat := [0, 1, 2, 3, 4, 5, 6]

/-- Items in groups: those of each group, in `memberGroups` order, each group in
the order the items came. -/
def inGroups {α : Type} (group : α → Nat) (items : List α) : List α :=
  memberGroups.flatMap fun k => items.filter (group · == k)

/-- The group of a platform's item. -/
def _root_.Buttermilk.PlatformItem.group : PlatformItem → Nat
  | .type .in _ => 0
  | .type .out _ => 1
  | .type .inOut _ => 2
  | .op o => 3 + (if o.assumes.isEmpty then 0 else 1) + (if o.promises.isEmpty then 0 else 2)

/-- The file with each platform's members in groups. -/
def _root_.Buttermilk.File.grouped (file : File) : File :=
  { file with decls := file.decls.map fun
      | .platform p => .platform { p with items := inGroups PlatformItem.group p.items }
      | d => d }

/-- Whether `t`, after `prev`, starts a member of a platform: `fn`, `in`, `out` or
`type`, but not `out` or `type` after `in` or `out`. -/
def startsMember (prev : Option Tok) (t : Tok) : Bool :=
  t.1 == .word && (t.2 == "fn" || t.2 == "in" || t.2 == "out" || t.2 == "type") &&
    !(prev.any fun p => p.1 == .word && (p.2 == "in" || p.2 == "out"))

/-- A platform's body, cut where each member starts. -/
def cutMembers : List Tok → List (List Tok)
  | [] => []
  | t :: rest =>
    match cutMembers rest with
    | [] => [[t]]
    | c :: cs => if c.head?.any (startsMember (some t)) then [t] :: c :: cs else (t :: c) :: cs

/-- The group of a member, from its tokens. -/
def memberGroup : List Tok → Nat
  | (.word, "in") :: (.word, "out") :: _ => 2
  | (.word, "in") :: _ => 0
  | (.word, "out") :: _ => 1
  | (.word, "fn") :: rest =>
    3 + (if rest.contains (.word, "assumes") then 1 else 0) + (if rest.contains (.word, "promises") then 2 else 0)
  | _ => 0

/-- A platform's body with its members in groups. -/
def groupBody (body : List Tok) : List Tok :=
  (inGroups memberGroup (cutMembers body)).flatten

/-- Tokens with each platform's members in groups: what lies between a platform's
`{` and the `}` after it. -/
def groupPlatforms : List Tok → List Tok
  | t :: name :: brace :: more =>
    if t == (.word, "platform") && brace.1 == .openBrace then
      t :: name :: brace :: (groupBody (more.takeWhile (·.1 != .closeBrace)) ++
        groupPlatforms (more.dropWhile (·.1 != .closeBrace)))
    else t :: groupPlatforms (name :: brace :: more)
  | ts => ts
termination_by ts => ts.length
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have := (List.dropWhile_suffix (l := more) (fun x : Tok => x.1 != .closeBrace)).length_le
      omega
-- #endregion order

theorem flatten_cutMembers : ∀ ts : List Tok, (cutMembers ts).flatten = ts
  | [] => rfl
  | t :: rest => by
    have ih := flatten_cutMembers rest
    unfold cutMembers
    split
    · rename_i h; rw [h] at ih; simp_all
    · rename_i c cs h
      rw [h] at ih
      split <;> simp_all

theorem mem_inGroups {α : Type} (group : α → Nat) (items : List α) (x : α)
    (h : x ∈ inGroups group items) : x ∈ items := by
  simp only [inGroups, List.mem_flatMap, List.mem_filter] at h
  obtain ⟨_, _, hx, _⟩ := h
  exact hx

theorem mem_groupBody (body : List Tok) (t : Tok) (h : t ∈ groupBody body) : t ∈ body := by
  simp only [groupBody, List.mem_flatten] at h
  obtain ⟨c, hc, ht⟩ := h
  have := mem_inGroups _ _ c hc
  rw [← flatten_cutMembers body]
  exact List.mem_flatten.mpr ⟨c, this, ht⟩

theorem mem_groupPlatforms (ts : List Tok) : ∀ t, t ∈ groupPlatforms ts → t ∈ ts := by
  induction ts using groupPlatforms.induct with
  | case1 u name brace more hif ih =>
    intro t h
    rw [groupPlatforms] at h
    simp only [hif, ite_true, List.mem_cons, List.mem_append] at h ⊢
    rcases h with h | h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ((List.takeWhile_prefix _).subset (mem_groupBody _ _ h))))
    · exact .inr (.inr (.inr ((List.dropWhile_suffix _).subset (ih t h))))
  | case2 u name brace more hif ih =>
    intro t h
    rw [groupPlatforms] at h
    simp only [hif, Bool.false_eq_true, ite_false] at h
    rcases List.mem_cons.mp h with h | h
    · simp [h]
    · exact List.mem_cons_of_mem _ (ih t h)
  | case3 ts hne =>
    intro t h
    rw [groupPlatforms] at h
    · exact h
    · exact hne

end ButtermilkText
