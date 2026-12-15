import ButtermilkText.FormatSpec
import ButtermilkText.Format

/-!
# Formatting proofs

The promises stated in `ButtermilkText/FormatSpec.lean` (notebook:
reference/formatting), proved of the real reader, AST and formatter.
-/

open Buttermilk

namespace ButtermilkText


theorem writeAll_append (a b : List Cst) :
    Cst.writeAll (a ++ b) = Cst.writeAll a ++ Cst.writeAll b := by
  induction a with
  | nil => simp [Cst.writeAll]
  | cons x xs ih => simp [Cst.writeAll, ih, String.append_assoc]

theorem writeAll_singleton (x : Cst) : Cst.writeAll [x] = x.write := by
  simp [Cst.writeAll]

theorem write_node (k : SyntaxKind) (cs : List Cst) :
    (Cst.node k cs).write = Cst.writeAll cs := by
  simp [Cst.write]

theorem write_token (k : SyntaxKind) (t : String) (p : Position) :
    (Cst.token k t p).write = t := by
  simp [Cst.write]

/-- The runs hold every character, in order. -/
theorem runs_flatten (cs : List Char) : ((runs cs).map (·.2)).flatten = cs := by
  induction cs using runs.induct with
  | case1 => simp [runs]
  | case2 c cs h ih => rw [runs]; simp [h, ih]
  | case3 c cs h same ih =>
    rw [runs]
    simp only [h, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.flatten_cons]
    simp only [same] at ih
    rw [ih, List.cons_append, List.takeWhile_append_dropWhile]

/-- Placing runs keeps their text. -/
theorem place_text (here : Position) (rs : List (LexKind × List Char)) :
    String.join ((place here rs).1.map (·.text)) = String.ofList (rs.map (·.2)).flatten := by
  induction rs generalizing here with
  | nil => simp [place]
  | cons r rs ih =>
    obtain ⟨k, chars⟩ := r
    simp [place, ih, String.ofList_append]

/-- Reading keeps every character: what is read so far, and the runs still to read,
write back as the text. -/
theorem readItems_write (endOfText : Position) :
    ∀ (ls : List Lexeme) (expect : Expect) (file decl out : List Cst),
      (expect = .typeKeyword → decl = []) →
      readItems endOfText ls expect file decl = .ok out →
      Cst.writeAll out =
        Cst.writeAll file.reverse ++ Cst.writeAll decl.reverse ++ String.join (ls.map (·.text)) := by
  intro ls
  induction ls with
  | nil =>
    intro expect file decl out hdecl h
    cases expect <;> simp [readItems] at h
    subst h
    simp [hdecl rfl, Cst.writeAll]
  | cons l rest ih =>
    intro expect file decl out hdecl h
    obtain ⟨kind, text, position⟩ := l
    cases kind <;> cases expect <;> simp only [readItems] at h
    all_goals (try split at h)
    all_goals
      first
      | (cases h; done)
      | (have key := ih _ _ _ _ (by intros; first | rfl | simp_all) h
         rw [key]
         simp_all [List.reverse_cons, writeAll_append, writeAll_singleton, write_node, write_token, String.append_assoc, Cst.writeAll])

-- #region lossless
/-- Lossless: a CST read from text writes back as exactly that text. -/
theorem lossless : Lossless readCst Cst.write := by
  intro text cst h
  cases hr : readItems (lex text).2 (lex text).1 .typeKeyword [] [] with
  | error e => simp [readCst, hr, Except.map] at h
  | ok out =>
    simp [readCst, hr, Except.map] at h
    subst h
    rw [write_node, readItems_write _ _ _ _ _ _ (fun _ => rfl) hr]
    simp only [List.reverse_nil, Cst.writeAll, String.empty_append]
    rw [lex, place_text, runs_flatten, String.ofList_toList]

-- #endregion lossless

-- #region same-ast
/-- Same AST: `parse` reads through the CST, so this holds by its definition. -/
theorem sameAst : SameAst readCst Cst.toAst := fun _ => rfl
-- #endregion same-ast

end ButtermilkText
