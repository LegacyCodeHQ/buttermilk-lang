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

-- Meaning kept and idempotent rest on two facts: every name and representation
-- read from text is a word (`read_words`), and words in the layout read back as
-- themselves (`read_render`).
/-- A word: at least one character, each of the kind `lex` reads as a word. -/
def Word (s : String) : Prop := s.toList ≠ [] ∧ ∀ c ∈ s.toList, LexKind.of c = .word

/-- A declaration's name and representation, if the node is a declaration. -/
def pairOf : Cst → Option (String × String)
  | .node .typeDecl children => do
    let (n, _) ← tokenOf .name children
    let (r, _) ← tokenOf .representation children
    pure (n, r)
  | _ => none

/-- A file's names and representations, in order. -/
def Cst.pairs : Cst → List (String × String)
  | .node .file children => children.filterMap pairOf
  | _ => []

/-- One declaration in the layout, with its line break. -/
def declText (p : String × String) : String :=
  "type" ++ " " ++ p.1 ++ ":" ++ " " ++ p.2 ++ "\n"

/-- Declarations in the layout. -/
def render (ps : List (String × String)) : String :=
  String.join (ps.map declText)

theorem layoutDecl_eq (x : Cst) :
    layoutDecl x = (pairOf x).map fun p => "type" ++ " " ++ p.1 ++ ":" ++ " " ++ p.2 := by
  rcases x with ⟨k, t, p⟩ | ⟨k, cs⟩
  · simp [layoutDecl, pairOf]
  · cases k <;> simp [layoutDecl, pairOf]
    cases tokenOf .name cs <;> simp
    cases tokenOf .representation cs <;> simp

theorem layout_eq (c : Cst) : c.layout = render c.pairs := by
  rcases c with ⟨k, t, p⟩ | ⟨k, cs⟩
  · simp [Cst.layout, Cst.pairs, render]
  · cases k <;> simp only [Cst.layout, Cst.pairs, render, List.map_nil, String.join] <;> try rfl
    congr 1
    rw [List.map_filterMap, List.map_filterMap]
    congr 1
    funext x
    rw [layoutDecl_eq, Option.map_map]
    rfl

theorem declOf_pair (x : Cst) :
    ((declOf x).bind fun
      | .type { name, body := .stored representation } => some (name.text, representation.text)
      | _ => none) = pairOf x := by
  rcases x with ⟨k, t, p⟩ | ⟨k, cs⟩
  · simp [declOf, pairOf]
  · cases k <;> simp [declOf, pairOf]
    cases tokenOf .name cs <;> simp
    cases tokenOf .representation cs <;> simp

theorem shape_toAst (c : Cst) : c.toAst.shape = c.pairs := by
  rcases c with ⟨k, t, p⟩ | ⟨k, cs⟩
  · simp [Cst.toAst, Cst.pairs, File.shape]
  · cases k <;> simp only [Cst.toAst, Cst.pairs, File.shape, List.filterMap_nil]
    rw [List.filterMap_filterMap]
    congr 1
    funext x
    exact declOf_pair x

/-- Runs that are not colons: a non-empty run of one kind, followed by text that
does not start with that kind, is read as that run. -/
theorem runs_run (k : LexKind) (hk : k ≠ .colon) (c : Char) (cs rest : List Char)
    (hc : LexKind.of c = k) (hcs : ∀ d ∈ cs, LexKind.of d = k)
    (hrest : ∀ d ∈ rest.head?, LexKind.of d ≠ k) :
    runs (c :: cs ++ rest) = (k, c :: cs) :: runs rest := by
  have htake : (cs ++ rest).takeWhile (fun d => LexKind.of d == LexKind.of c) = cs := by
    induction cs with
    | nil =>
      cases rest with
      | nil => rfl
      | cons d ds => simp_all
    | cons d ds ih => simp_all
  have hdrop : (cs ++ rest).dropWhile (fun d => LexKind.of d == LexKind.of c) = rest := by
    induction cs with
    | nil =>
      cases rest with
      | nil => rfl
      | cons d ds => simp_all
    | cons d ds ih => simp_all
  subst hc
  rw [List.cons_append, runs]
  have : ¬ (LexKind.of c == .colon) = true := by simp [hk]
  simp only [this, Bool.false_eq_true, ↓reduceIte, htake, hdrop]

/-- A colon is a run on its own. -/
theorem runs_colon (rest : List Char) : runs (':' :: rest) = (.colon, [':']) :: runs rest := by
  rw [runs]; rfl

/-- Runs the lexer would make: each non-empty and of one kind, a colon run a single
colon, and no run followed by another of its kind, unless both are colons. -/
def Good : List (LexKind × List Char) → Prop
  | [] => True
  | (k, cs) :: rest =>
    cs ≠ [] ∧ (∀ d ∈ cs, LexKind.of d = k) ∧ (k = .colon → cs = [':']) ∧
      (k ≠ .colon → ∀ r ∈ rest.head?, r.1 ≠ k) ∧ Good rest

/-- Good runs are read back as themselves. -/
theorem runs_good : ∀ rs, Good rs → runs (rs.map (·.2)).flatten = rs
  | [], _ => by simp [runs]
  | (k, cs) :: rest, ⟨hne, hall, hcolon, hnext, hgood⟩ => by
    by_cases hk : k = .colon
    · have := hcolon hk
      subst hk; subst this
      simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append]
      rw [runs_colon, runs_good rest hgood]
    · obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hne
      simp only [List.map_cons, List.flatten_cons]
      rw [runs_run k hk c cs' _ (hall c (by simp)) (fun d hd => hall d (by simp [hd]))]
      · rw [runs_good rest hgood]
      · intro d hd
        match rest, hgood, hnext with
        | [], _, _ => simp at hd
        | (k2, cs2) :: rest2, ⟨hne2, hall2, _, _, _⟩, hn =>
          obtain ⟨c2, cs2', rfl⟩ := List.exists_cons_of_ne_nil hne2
          simp at hd
          subst hd
          rw [hall2 _ (by simp)]
          exact hn hk (k2, c2 :: cs2') (by simp)

/-- The runs of one declaration in the layout. -/
def seg (p : String × String) : List (LexKind × List Char) :=
  [(.word, ['t', 'y', 'p', 'e']), (.whitespace, [' ']), (.word, p.1.toList), (.colon, [':']),
   (.whitespace, [' ']), (.word, p.2.toList), (.whitespace, ['\n'])]

theorem render_toList (ps : List (String × String)) :
    (render ps).toList = ((ps.flatMap seg).map (·.2)).flatten := by
  induction ps with
  | nil => simp [render]
  | cons p ps ih =>
    simp only [render, List.map_cons, String.join_cons] at *
    simp [String.toList_append, ih, declText, seg]

theorem segs_head (ps : List (String × String)) : ∀ r ∈ (ps.flatMap seg).head?, r.1 = .word := by
  cases ps with
  | nil => simp
  | cons p ps => simp [seg]

theorem good_segs (ps : List (String × String)) (h : ∀ p ∈ ps, Word p.1 ∧ Word p.2) :
    Good (ps.flatMap seg) := by
  induction ps with
  | nil => simp [Good]
  | cons p ps ih =>
    obtain ⟨⟨hn1, hn2⟩, ⟨hr1, hr2⟩⟩ := h p (by simp)
    have hrest := ih (fun q hq => h q (by simp [hq]))
    have hhead := segs_head ps
    simp only [List.flatMap_cons, seg, List.cons_append, List.nil_append, Good]
    repeat' constructor
    all_goals first
      | decide
      | assumption
      | (intro _ r hr; rw [hhead r hr]; decide)
      | (intro h; exact absurd rfl h)
      | (intro _ r hr; simp at hr; subst hr; simp)
      | simp

theorem runs_render (ps : List (String × String)) (h : ∀ p ∈ ps, Word p.1 ∧ Word p.2) :
    runs (render ps).toList = ps.flatMap seg := by
  rw [render_toList]; exact runs_good _ (good_segs ps h)

theorem place_kt (here : Position) (rs : List (LexKind × List Char)) :
    (place here rs).1.map (fun l => (l.kind, l.text)) = rs.map (fun r => (r.1, String.ofList r.2)) := by
  induction rs generalizing here with
  | nil => simp [place]
  | cons r rs ih => obtain ⟨k, cs⟩ := r; simp [place, ih]

/-- Reading the lexemes of declarations in the layout gives back those declarations. -/
theorem read_segs (e : Position) : ∀ (ps : List (String × String)) (ls : List Lexeme) (file : List Cst),
    ls.map (fun l => (l.kind, l.text)) = (ps.flatMap seg).map (fun r => (r.1, String.ofList r.2)) →
    ∃ out, readItems e ls .typeKeyword file [] = .ok out ∧
      out.filterMap pairOf = file.reverse.filterMap pairOf ++ ps
  | [], ls, file, h => by
    have : ls = [] := by simpa using h
    subst this
    exact ⟨file.reverse, by simp [readItems], by simp⟩
  | p :: ps, ls, file, h => by
    match ls, h with
    | ⟨k1, t1, q1⟩ :: ⟨k2, t2, q2⟩ :: ⟨k3, t3, q3⟩ :: ⟨k4, t4, q4⟩ :: ⟨k5, t5, q5⟩ ::
        ⟨k6, t6, q6⟩ :: ⟨k7, t7, q7⟩ :: rest, h =>
      simp only [List.flatMap_cons, seg, List.map_cons, List.cons_append, List.nil_append,
        List.cons.injEq, Prod.mk.injEq, String.ofList_toList] at h
      obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩,
        hrest⟩ := h
      obtain ⟨out, hout, hpairs⟩ := read_segs e ps rest _ hrest
      refine ⟨out, ?_, ?_⟩
      · rw [← hout]; rfl
      · rw [hpairs]
        simp [List.reverse_cons, List.filterMap_append, pairOf, tokenOf]
    | [], h => simp [seg] at h
    | [_], h => simp [seg] at h
    | [_, _], h => simp [seg] at h
    | [_, _, _], h => simp [seg] at h
    | [_, _, _, _], h => simp [seg] at h
    | [_, _, _, _, _], h => simp [seg] at h
    | [_, _, _, _, _, _], h => simp [seg] at h

theorem mem_takeWhile {p : Char → Bool} : ∀ {l : List Char} {x : Char},
    x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: l, x, h => by
    by_cases ha : p a = true
    · simp [List.takeWhile_cons, ha] at h
      rcases h with rfl | h
      · exact ha
      · exact mem_takeWhile h
    · simp [List.takeWhile_cons, ha] at h

/-- Every run is non-empty, and each of its characters is of its kind. -/
theorem runs_props (cs : List Char) :
    ∀ r ∈ runs cs, r.2 ≠ [] ∧ ∀ d ∈ r.2, LexKind.of d = r.1 := by
  induction cs using runs.induct with
  | case1 => simp [runs]
  | case2 c cs h ih =>
    rw [runs]; simp only [h, ↓reduceIte]
    intro r hr
    simp at hr
    rcases hr with rfl | hr
    · simp at h; simp [h]
    · exact ih r hr
  | case3 c cs h same ih =>
    rw [runs]; simp only [h, Bool.false_eq_true, ↓reduceIte]
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · refine ⟨by simp, fun d hd => ?_⟩
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · rfl
      · simpa using mem_takeWhile hd
    · exact ih r hr

/-- A lexeme is good when its text is non-empty and each character is of its kind. -/
def LGood (l : Lexeme) : Prop := l.text.toList ≠ [] ∧ ∀ d ∈ l.text.toList, LexKind.of d = l.kind

theorem place_good (here : Position) (rs : List (LexKind × List Char))
    (h : ∀ r ∈ rs, r.2 ≠ [] ∧ ∀ d ∈ r.2, LexKind.of d = r.1) :
    ∀ l ∈ (place here rs).1, LGood l := by
  induction rs generalizing here with
  | nil => simp [place]
  | cons r rs ih =>
    obtain ⟨k, cs⟩ := r
    intro l hl
    simp only [place, List.mem_cons] at hl
    rcases hl with rfl | hl
    · have := h (k, cs) (by simp)
      simpa [LGood, String.toList_ofList] using this
    · exact ih _ (fun r hr => h r (by simp [hr])) l hl

theorem lex_good (text : String) : ∀ l ∈ (lex text).1, LGood l :=
  place_good _ _ (runs_props _)

theorem tokenOf_mem (k : SyntaxKind) (cs : List Cst) (t : String) (q : Position)
    (h : tokenOf k cs = some (t, q)) : Cst.token k t q ∈ cs := by
  obtain ⟨a, ha, hf⟩ := List.exists_of_findSome?_eq_some h
  rcases a with ⟨k', t', q'⟩ | ⟨k', cs'⟩
  · by_cases hk : k' = k
    · subst hk; simp at hf; obtain ⟨rfl, rfl⟩ := hf; exact ha
    · simp [hk] at hf
  · simp at hf

/-- Every declaration among these has words for its name and representation. -/
def FileWords (xs : List Cst) : Prop :=
  ∀ x ∈ xs, ∀ p, pairOf x = some p → Word p.1 ∧ Word p.2

/-- Every name and representation token among these is a word. -/
def DeclWords (d : List Cst) : Prop :=
  ∀ k t q, Cst.token k t q ∈ d → k = .name ∨ k = .representation → Word t

theorem node_words (d : List Cst) (hd : DeclWords d) :
    ∀ p, pairOf (Cst.node .typeDecl d.reverse) = some p → Word p.1 ∧ Word p.2 := by
  intro p hp
  have hd' : DeclWords d.reverse := fun k t q hm hk => hd k t q (by simpa using hm) hk
  generalize d.reverse = ch at hp hd'
  simp only [pairOf] at hp
  cases hn : tokenOf .name ch with
  | none => simp [hn] at hp
  | some nv =>
    obtain ⟨n, nq⟩ := nv
    cases hr : tokenOf .representation ch with
    | none => simp [hn, hr] at hp
    | some rv =>
      obtain ⟨r, rq⟩ := rv
      simp [hn, hr] at hp
      subst hp
      exact ⟨hd' _ _ _ (tokenOf_mem _ _ _ _ hn) (Or.inl rfl),
        hd' _ _ _ (tokenOf_mem _ _ _ _ hr) (Or.inr rfl)⟩

theorem decl_nil : DeclWords [] := by intro _ _ _ h; simp at h

theorem decl_cons {d : List Cst} {k : SyntaxKind} {t : String} {q : Position} (hd : DeclWords d)
    (ht : k = .name ∨ k = .representation → Word t) : DeclWords (Cst.token k t q :: d) := by
  intro k' t' q' hm hk
  simp only [List.mem_cons] at hm
  rcases hm with hm | hm
  · cases hm; exact ht hk
  · exact hd k' t' q' hm hk

theorem file_cons_token {f : List Cst} {k : SyntaxKind} {t : String} {q : Position}
    (hf : FileWords f) : FileWords (Cst.token k t q :: f) := by
  intro x hx p hp
  simp only [List.mem_cons] at hx
  rcases hx with rfl | hx
  · simp [pairOf] at hp
  · exact hf x hx p hp

theorem file_cons_node {f : List Cst} {x : Cst} (hf : FileWords f)
    (hx : ∀ p, pairOf x = some p → Word p.1 ∧ Word p.2) : FileWords (x :: f) := by
  intro y hy p hp
  simp only [List.mem_cons] at hy
  rcases hy with rfl | hy
  · exact hx p hp
  · exact hf y hy p hp

theorem readItems_words (e : Position) : ∀ (ls : List Lexeme), (∀ l ∈ ls, LGood l) →
    ∀ expect file decl out, FileWords file → DeclWords decl →
    readItems e ls expect file decl = .ok out → FileWords out
  | [], _, expect, file, decl, out, hf, _, h => by
    cases expect <;> simp [readItems] at h
    subst h
    intro x hx
    exact hf x (by simpa using hx)
  | l :: rest, hg, expect, file, decl, out, hf, hd, h => by
    have hl := hg l (by simp)
    have hrest : ∀ l ∈ rest, LGood l := fun l' h' => hg l' (by simp [h'])
    obtain ⟨kind, text, position⟩ := l
    have hw : kind = .word → Word text := by
      intro hk; subst hk; exact hl
    have hno : ∀ {k : SyntaxKind}, k ≠ .name → k ≠ .representation →
        k = .name ∨ k = .representation → Word text := by
      intro k h1 h2 hk; rcases hk with hk | hk <;> contradiction
    cases kind <;> cases expect <;> simp only [readItems] at h
    all_goals (try split at h)
    all_goals first
      | (cases h; done)
      | (refine readItems_words e rest hrest _ _ _ _ ?_ ?_ h <;> first
          | exact hf
          | exact hd
          | exact decl_nil
          | exact file_cons_token hf
          | exact decl_cons hd (fun _ => hw rfl)
          | exact decl_cons hd (hno (by decide) (by decide))
          | exact decl_cons decl_nil (hno (by decide) (by decide))
          | exact file_cons_node hf (node_words _ (decl_cons hd (fun _ => hw rfl))))

/-- Every name and representation read from text is a word. -/
theorem read_words (text : String) (c : Cst) (h : readCst text = .ok c) :
    ∀ p ∈ c.pairs, Word p.1 ∧ Word p.2 := by
  cases hr : readItems (lex text).2 (lex text).1 .typeKeyword [] [] with
  | error e => simp [readCst, hr, Except.map] at h
  | ok out =>
    simp [readCst, hr, Except.map] at h
    subst h
    have hw := readItems_words _ _ (lex_good text) _ _ _ _
      (by intro x hx; simp at hx) decl_nil hr
    intro p hp
    simp only [Cst.pairs, List.mem_filterMap] at hp
    obtain ⟨x, hx, hpx⟩ := hp
    exact hw x hx p hpx

/-- Words in the layout read back as themselves. -/
theorem read_render (ps : List (String × String)) (h : ∀ p ∈ ps, Word p.1 ∧ Word p.2) :
    ∃ c, readCst (render ps) = .ok c ∧ c.pairs = ps := by
  have hmap : (lex (render ps)).1.map (fun l => (l.kind, l.text)) =
      (ps.flatMap seg).map (fun r => (r.1, String.ofList r.2)) := by
    rw [lex, runs_render ps h, place_kt]
  obtain ⟨out, hout, hpairs⟩ := read_segs (lex (render ps)).2 ps _ [] hmap
  refine ⟨Cst.node .file out, ?_, ?_⟩
  · simp [readCst, hout, Except.map]
  · simp [Cst.pairs, hpairs]

-- #region meaning-kept
/-- Meaning kept: formatted text reads, and has the same names and representations,
in the same order, as the text it was formatted from. -/
theorem meaningKept : MeaningKept format := by
  intro text formatted h
  cases hc : readCst text with
  | error e => simp [format, hc, Except.map] at h
  | ok c =>
    simp [format, hc, Except.map] at h
    subst h
    obtain ⟨c', hc', hpairs⟩ := read_render c.pairs (read_words text c hc)
    refine ⟨c.toAst, c'.toAst, ?_, ?_, ?_⟩
    · simp [parse, hc, Except.map]
    · rw [layout_eq]; simp [parse, hc', Except.map]
    · rw [shape_toAst, shape_toAst, hpairs]
-- #endregion meaning-kept

-- #region idempotent
/-- Idempotent: formatting formatted text gives it back unchanged. -/
theorem idempotent : Idempotent format := by
  intro text formatted h
  cases hc : readCst text with
  | error e => simp [format, hc, Except.map] at h
  | ok c =>
    simp [format, hc, Except.map] at h
    subst h
    obtain ⟨c', hc', hpairs⟩ := read_render c.pairs (read_words text c hc)
    rw [layout_eq]
    simp [format, hc', Except.map, layout_eq, hpairs]
-- #endregion idempotent

end ButtermilkText
