import ButtermilkText.FormatSpec
import ButtermilkText.Format

/-!
# Formatting proofs

The promises stated in `ButtermilkText/FormatSpec.lean` (notebook:
reference/formatting), proved of the real reader, AST and formatter.

None of these proofs reads the grammar. The grammar reads significant tokens by
kind and text only, so Meaning kept and Idempotent rest on one fact about the lexer:
the layout's text lexes back into the same significant tokens (`lex_printToks`).
-/

open Buttermilk

namespace ButtermilkText

/-! ## Positions -/

theorem Value.mapNames_comp (g h : Position → Position) :
    ∀ ns : List Name, Value.mapNames h (Value.mapNames g ns) = Value.mapNames (h ∘ g) ns
  | [] => by simp [Value.mapNames]
  | _ :: ns => by simp [Value.mapNames, Value.mapNames_comp g h ns]

mutual
theorem Value.mapPositions_comp (g h : Position → Position) :
    ∀ v : Value, (v.mapPositions g).mapPositions h = v.mapPositions (h ∘ g)
  | .decimal _ _ => by simp [Value.mapPositions]
  | .number _ _ => by simp [Value.mapPositions]
  | .text _ _ => by simp [Value.mapPositions]
  | .parts fields _ => by simp [Value.mapPositions, Value.mapFields_comp g h fields]
  | .tag _ fields => by simp [Value.mapPositions, Value.mapFields_comp g h fields]
  | .path _ names => by simp [Value.mapPositions, Value.mapNames_comp g h names]
  | .binary _ left right => by
    simp [Value.mapPositions, Value.mapPositions_comp g h left, Value.mapPositions_comp g h right]
  | .call _ args => by simp [Value.mapPositions, Value.mapArgs_comp g h args]
  | .range left right _ => by simp [Value.mapPositions, Value.mapPositions_comp g h left, Value.mapPositions_comp g h right]
  | .list items _ => by simp [Value.mapPositions, Value.mapArgs_comp g h items]
  | .listAppend target item _ _ => by
    simp [Value.mapPositions, Value.mapPositions_comp g h target, Value.mapPositions_comp g h item]
  | .method target _ args _ => by
    simp [Value.mapPositions, Value.mapPositions_comp g h target, Value.mapArgs_comp g h args]
  | .matchValue _ _ arms _ => by simp [Value.mapPositions, Value.mapArms_comp g h arms]
  | .matchCall _ args arms _ => by
    simp [Value.mapPositions, Value.mapArgs_comp g h args, Value.mapArms_comp g h arms]

  | .forValue _ collection _ _ initial body _ => by
    simp [Value.mapPositions, Value.mapPositions_comp g h collection, Value.mapPositions_comp g h initial,
      Value.mapBranch_comp g h body]
  | .ifValue _ left right _ yes no _ => by
    simp [Value.mapPositions, Value.mapPositions_comp g h left, Value.mapPositions_comp g h right,
      Value.mapBranch_comp g h yes, Value.mapBranch_comp g h no]
  | .convert _ value => by simp [Value.mapPositions, Value.mapPositions_comp g h value]

theorem Value.mapBranch_comp (g h : Position → Position) :
    ∀ branch : ConditionalBranch Value, Value.mapBranch h (Value.mapBranch g branch) =
      Value.mapBranch (h ∘ g) branch
  | ⟨none, result⟩ => by simp [Value.mapBranch, Value.mapPositions_comp g h result]
  | ⟨some steps, result⟩ => by
    simp [Value.mapBranch, Value.mapSteps_comp g h steps, Value.mapPositions_comp g h result]

theorem Value.mapArms_comp (g h : Position → Position) :
    ∀ arms : List (MatchArm Value), Value.mapArms h (Value.mapArms g arms) =
      Value.mapArms (h ∘ g) arms
  | [] => by rfl
  | ⟨_, none, value⟩ :: arms => by
    simp [Value.mapArms, Value.mapPositions_comp g h value, Value.mapArms_comp g h arms]
  | ⟨_, some steps, value⟩ :: arms => by
    simp [Value.mapArms, Value.mapSteps_comp g h steps, Value.mapPositions_comp g h value,
      Value.mapArms_comp g h arms]

theorem Value.mapSteps_comp (g h : Position → Position) :
    ∀ steps : List Step, Value.mapSteps h (Value.mapSteps g steps) = Value.mapSteps (h ∘ g) steps
  | [] => by rfl
  | .bind _ _ value :: steps => by
    simp [Value.mapSteps, Value.mapPositions_comp g h value, Value.mapSteps_comp g h steps]
  | .call _ _ args :: steps => by
    simp [Value.mapSteps, Value.mapArgs_comp g h args, Value.mapSteps_comp g h steps]
  | .ask _ _ _ _ args :: steps => by
    simp [Value.mapSteps, Value.mapArgs_comp g h args, Value.mapSteps_comp g h steps]

theorem Value.mapArgs_comp (g h : Position → Position) :
    ∀ vs : List Value, Value.mapArgs h (Value.mapArgs g vs) = Value.mapArgs (h ∘ g) vs
  | [] => by simp [Value.mapArgs]
  | v :: vs => by simp [Value.mapArgs, Value.mapPositions_comp g h v, Value.mapArgs_comp g h vs]

theorem Value.mapFields_comp (g h : Position → Position) :
    ∀ fs : List (Name × Value), Value.mapFields h (Value.mapFields g fs) = Value.mapFields (h ∘ g) fs
  | [] => by simp [Value.mapFields]
  | (_, v) :: fs => by
    simp [Value.mapFields, Value.mapPositions_comp g h v, Value.mapFields_comp g h fs]
end

theorem TypeDecl.mapPositions_comp (g h : Position → Position) (t : TypeDecl) :
    (t.mapPositions g).mapPositions h = t.mapPositions (h ∘ g) := by
  obtain ⟨name, body⟩ := t
  cases body <;> simp [TypeDecl.mapPositions, Name.mapPosition, Function.comp_def]

theorem Condition.mapValues_comp (a b : Value → Value) (c : Condition) :
    (c.mapValues b).mapValues a = c.mapValues (a ∘ b) := by
  induction c with
  | compare => rfl
  | both _ _ ihl ihr => simp [Condition.mapValues, ihl, ihr]
  | either _ _ ihl ihr => simp [Condition.mapValues, ihl, ihr]

theorem ContractOpDecl.mapPositions_comp (g h : Position → Position) (o : ContractOpDecl) :
    (o.mapPositions g).mapPositions h = o.mapPositions (h ∘ g) := by
  simp [ContractOpDecl.mapPositions, Name.mapPosition, Function.comp_def, Condition.mapValues_comp, Value.mapPositions_comp]

theorem Decl.mapPositions_comp (g h : Position → Position) (d : Decl) :
    (d.mapPositions g).mapPositions h = d.mapPositions (h ∘ g) := by
  cases d with
  | type t => simp [Decl.mapPositions, TypeDecl.mapPositions_comp]
  | value v => simp [Decl.mapPositions, Name.mapPosition, Value.mapPositions_comp]
  | op d =>
    obtain ⟨type, form⟩ := d
    cases form <;> simp [Decl.mapPositions, Name.mapPosition, Value.mapPositions_comp,
      Function.comp_def]
  | fn m =>
    simp only [Decl.mapPositions, Name.mapPosition, Value.mapPositions_comp, List.map_map, Option.map_map, Function.comp_def, FieldAddend.mapPosition_comp, Condition.mapValues_comp]
    congr 2
    apply List.map_congr_left
    intro st _
    cases st <;> simp [Value.mapPositions_comp, Function.comp_def]
  | platform p =>
    simp only [Decl.mapPositions, Name.mapPosition, List.map_map]
    congr 2
    apply List.map_congr_left
    intro it _
    cases it <;> simp [TypeDecl.mapPositions_comp, ContractOpDecl.mapPositions_comp]
  | test t =>
    simp only [Decl.mapPositions, Name.mapPosition, List.map_map]
    congr 2
    apply List.map_congr_left
    intro l _
    cases l <;> simp [Value.mapPositions_comp, Function.comp_def]

/-- Erasing positions forgets every earlier change of positions. -/
theorem File.erase_mapPositions (file : File) (g : Position → Position) :
    (file.mapPositions g).erase = file.erase := by
  simp only [File.erase, File.mapPositions, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro d _
    simp [Name.mapPosition, Function.comp_def]
  · apply List.map_congr_left
    intro d _
    simp only [Function.comp_apply, Decl.mapPositions_comp]
    rfl

/-! ## The CST holds the lexemes -/

theorem tokensAll_append (a b : List Cst) :
    Cst.tokensAll (a ++ b) = Cst.tokensAll a ++ Cst.tokensAll b := by
  induction a with
  | nil => simp [Cst.tokensAll]
  | cons x xs ih => simp [Cst.tokensAll, ih]

theorem tokens_node (k : NodeKind) (cs : List Cst) : (Cst.node k cs).tokens = Cst.tokensAll cs := by
  simp [Cst.tokens]

theorem tokensAll_singleton (x : Cst) : Cst.tokensAll [x] = x.tokens := by
  simp [Cst.tokensAll]

theorem tokens_toCst (l : Lexeme) : l.toCst.tokens = [l] := by
  simp [Lexeme.toCst, Cst.tokens]

theorem tokensAll_map_toCst (ls : List Lexeme) : Cst.tokensAll (ls.map Lexeme.toCst) = ls := by
  induction ls with
  | nil => simp [Cst.tokensAll]
  | cons l ls ih => simp [Cst.tokensAll, tokens_toCst, ih]

/-- Taking the leading whitespace keeps every lexeme. -/
theorem takeWhitespace_tokens : ∀ ls : List Lexeme,
    Cst.tokensAll (takeWhitespace ls).1 ++ (takeWhitespace ls).2 = ls
  | [] => by simp [takeWhitespace, Cst.tokensAll]
  | l :: rest => by
    unfold takeWhitespace
    split
    · have ih := takeWhitespace_tokens rest
      simp only [Cst.tokensAll, tokens_toCst, List.cons_append, List.nil_append, ih]
    · simp [Cst.tokensAll]

mutual
/-- Pouring lexemes into a shape keeps every lexeme, in order. -/
theorem build_tokens : ∀ (shape : Shape) (ls : List Lexeme),
    Cst.tokensAll (build shape ls).1 ++ (build shape ls).2 = ls
  | .token, ls => by
    have h := takeWhitespace_tokens ls
    unfold build
    split
    · rename_i ws l rest hws
      rw [hws] at h
      simp only [tokensAll_append, tokensAll_singleton, tokens_toCst, List.append_assoc,
        List.singleton_append] at h ⊢
      exact h
    · rename_i ws hws
      rw [hws] at h
      simpa using h
  | .node kind children, ls => by
    have h := takeWhitespace_tokens ls
    have hc := buildAll_tokens children (takeWhitespace ls).2
    simp only [build, tokensAll_append, tokensAll_singleton, tokens_node, List.append_assoc, hc, h]

/-- Pouring lexemes into shapes, one after another, keeps every lexeme, in order. -/
theorem buildAll_tokens : ∀ (shapes : List Shape) (ls : List Lexeme),
    Cst.tokensAll (buildAll shapes ls).1 ++ (buildAll shapes ls).2 = ls
  | [], ls => by simp [buildAll, Cst.tokensAll]
  | shape :: shapes, ls => by
    have h1 := build_tokens shape ls
    have h2 := buildAll_tokens shapes (build shape ls).2
    simp only [buildAll, tokensAll_append, List.append_assoc, h2, h1]
end

/-- A CST built from lexemes has exactly those lexemes as its tokens. -/
theorem tokens_buildCst (file : File) (ls : List Lexeme) : (buildCst file ls).tokens = ls := by
  simp only [buildCst, tokens_node, tokensAll_append, tokensAll_map_toCst]
  exact buildAll_tokens _ ls

/-! ## Runs -/

/-- A quote that a quote closes starts a text run. -/
theorem runs_text (cs body rest : List Char) (h : closeText cs = some (body, rest)) :
    runs ('"' :: cs) = (.text, '"' :: body ++ ['"']) :: runs rest := by
  rw [runs]
  simp only [↓reduceIte]
  split <;> simp_all

/-- A quote that no quote closes is a run on its own. -/
theorem runs_quote (cs : List Char) (h : closeText cs = none) :
    runs ('"' :: cs) = (.quote, ['"']) :: runs cs := by
  rw [runs]
  simp only [↓reduceIte]
  split <;> simp_all

/-- A quote is of the quote kind. -/
theorem LexKind.of_quote : LexKind.of '"' = .quote := by decide

/-- The runs hold every character, in order. -/
theorem runs_flatten (cs : List Char) : ((runs cs).map (·.2)).flatten = cs := by
  induction cs using runs.induct with
  | case1 => simp [runs]
  | case2 cs body rest h ih =>
    rw [runs_text cs body rest h]
    simp [ih, (closeText_some _ _ _ h).2]
  | case3 cs h ih =>
    rw [runs_quote cs h]
    simp [ih]
  | case4 c cs hq h ih => rw [runs]; simp [hq, h, ih]
  | case5 c cs hq h same ih =>
    rw [runs]
    simp only [hq, h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.flatten_cons]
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

theorem place_kt (here : Position) (rs : List (LexKind × List Char)) :
    (place here rs).1.map (fun l => (l.kind, l.text)) = rs.map (fun r => (r.1, String.ofList r.2)) := by
  induction rs generalizing here with
  | nil => simp [place]
  | cons r rs ih => obtain ⟨k, cs⟩ := r; simp [place, ih]

theorem mem_takeWhile {p : Char → Bool} : ∀ {l : List Char} {x : Char},
    x ∈ l.takeWhile p → p x = true
  | [], _, h => by simp at h
  | a :: l, x, h => by
    by_cases ha : p a = true
    · simp [ha] at h
      rcases h with rfl | h
      · exact ha
      · exact mem_takeWhile h
    · simp [ha] at h

/-- A run the lexer would make, other than a quote no quote closes: a text literal,
or else non-empty, each character of its kind, and a single character when its
kind is punctuation. -/
def RunGood (r : LexKind × List Char) : Prop :=
  (r.1 = .text ∧ ∃ body, TextBody body ∧ r.2 = '"' :: body ++ ['"']) ∨
    (r.1 ≠ .quote ∧ r.2 ≠ [] ∧ (∀ d ∈ r.2, LexKind.of d = r.1) ∧ (r.1.single = true → r.2.length = 1))

/-- Every run the lexer makes, but a quote no quote closes, is good. -/
theorem runs_good_runs (cs : List Char) : ∀ r ∈ runs cs, r.1 ≠ .quote → RunGood r := by
  induction cs using runs.induct with
  | case1 => simp [runs]
  | case2 cs body rest h ih =>
    rw [runs_text cs body rest h]
    intro x hx hq
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact .inl ⟨rfl, body, (closeText_some _ _ _ h).1, by simp⟩
    · exact ih x hx hq
  | case3 cs h ih =>
    rw [runs_quote cs h]
    intro x hx hq
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact absurd rfl hq
    · exact ih x hx hq
  | case4 c cs hq h ih =>
    rw [runs]; simp only [hq, h, ↓reduceDIte, ↓reduceIte]
    intro r hr hrq
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact .inr ⟨hrq, by simp, by simp, by simp⟩
    · exact ih r hr hrq
  | case5 c cs hq h same ih =>
    rw [runs]; simp only [hq, h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    intro r hr hrq
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · refine .inr ⟨hrq, by simp, fun d hd => ?_, fun hs => absurd hs h⟩
      simp only [List.mem_cons] at hd
      rcases hd with rfl | hd
      · rfl
      · simpa using mem_takeWhile hd
    · exact ih r hr hrq

/-- A significant token the lexer would make: not whitespace, and a good run. -/
def TokGood (t : Tok) : Prop := t.1 ≠ .whitespace ∧ RunGood (t.1, t.2.toList)

theorem place_runs_good (here : Position) (rs : List (LexKind × List Char))
    (h : ∀ r ∈ rs, r.1 ≠ .quote → RunGood r) :
    ∀ l ∈ (place here rs).1, l.kind ≠ .quote → RunGood (l.kind, l.text.toList) := by
  induction rs generalizing here with
  | nil => simp [place]
  | cons r rs ih =>
    obtain ⟨k, cs⟩ := r
    intro l hl
    simp only [place, List.mem_cons] at hl
    rcases hl with rfl | hl
    · simpa [String.toList_ofList] using h (k, cs) (by simp)
    · exact ih _ (fun r hr => h r (by simp [hr])) l hl

/-- The significant tokens of lexed text, when none is a quote that no quote closes,
are good. -/
theorem lex_toks_good (text : String)
    (hq : ∀ t ∈ (significant (lex text).1).map (fun l => (l.kind, l.text)), t.1 ≠ .quote) :
    ∀ t ∈ (significant (lex text).1).map (fun l => (l.kind, l.text)), TokGood t := by
  intro t ht
  have hnq := hq t ht
  simp only [List.mem_map, significant, List.mem_filter] at ht
  obtain ⟨l, ⟨hl, hk⟩, rfl⟩ := ht
  exact ⟨by simpa using hk, place_runs_good _ _ (runs_good_runs _) l hl hnq⟩

/-! ## The layout lexes back into its tokens -/

private theorem lineBreak_whitespace (n : Nat) :
    ∀ c ∈ (lineBreak n).toList, LexKind.of c = .whitespace := by
  intro c member
  simp only [lineBreak, String.toList_ofList, List.mem_cons] at member
  rcases member with rfl | member
  · decide
  · have same := List.eq_of_mem_replicate member
    subst c
    decide

private theorem gap_whitespace (ctx : FmtCtx) (p n : Tok) (f : List Tok) :
    ∀ c ∈ (gap ctx p n f).toList, LexKind.of c = .whitespace := by
  unfold gap
  cases gapKind ctx p n f with
  | line depth => exact lineBreak_whitespace depth
  | blankIn depth =>
    intro c member
    simp only [Gap.text, String.toList_append, List.mem_append] at member
    rcases member with member | member
    · simp at member
      subst member
      decide
    · exact lineBreak_whitespace depth c member
  | none | space | blankLine => decide

/-- A token as a run. -/
def tokRun (t : Tok) : LexKind × List Char := (t.1, t.2.toList)

/-- A gap as runs: none when it is empty. -/
def gapRuns (g : String) : List (LexKind × List Char) :=
  if g = "" then [] else [(.whitespace, g.toList)]

/-- The runs of the tokens after `prev`, each with its gap, and the final newline. -/
def afterRuns : FmtCtx → Tok → List Tok → List (LexKind × List Char)
  | _, _, [] => [(.whitespace, ['\n'])]
  | c, prev, next :: rest =>
    gapRuns (gap c prev next rest) ++ tokRun next :: afterRuns (c.step prev next rest) next rest

/-- The runs of tokens in the layout. -/
def printRuns : List Tok → List (LexKind × List Char)
  | [] => []
  | t :: ts => tokRun t :: afterRuns (FmtCtx.first t) t ts

theorem gapRuns_flatten (g : String) : ((gapRuns g).map (·.2)).flatten = g.toList := by
  unfold gapRuns; split <;> simp_all

theorem printAfter_toList : ∀ (c : FmtCtx) (prev : Tok) (ts : List Tok),
    (printAfter c prev ts).toList = ((afterRuns c prev ts).map (·.2)).flatten
  | _, _, [] => by simp [printAfter, afterRuns]
  | c, prev, next :: rest => by
    simp only [printAfter, afterRuns, String.toList_append, List.map_append, List.flatten_append,
      gapRuns_flatten, List.map_cons, List.flatten_cons, printAfter_toList _ next rest, tokRun,
      List.append_assoc]

theorem printToks_toList (ts : List Tok) :
    (printToks ts).toList = ((printRuns ts).map (·.2)).flatten := by
  cases ts with
  | nil => simp [printToks, printRuns]
  | cons t ts => simp [printToks, printRuns, printAfter_toList, tokRun]

/-- Runs that lex back as themselves: each good, and none but punctuation followed by
another of its kind. -/
def Good : List (LexKind × List Char) → Prop
  | [] => True
  | r :: rest => RunGood r ∧ (r.1.single = false → ∀ n ∈ rest.head?, n.1 ≠ r.1) ∧ Good rest

/-- A run of one kind that is not punctuation, followed by text that does not start
with that kind, is read as that run. -/
theorem runs_run (k : LexKind) (hk : k.single = false) (c : Char) (cs rest : List Char)
    (hq : c ≠ '"') (hc : LexKind.of c = k) (hcs : ∀ d ∈ cs, LexKind.of d = k)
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
  rw [List.cons_append, runs, ite_eq_right_of_eq_false _ _ (eq_false hq)]
  simp only [hk, Bool.false_eq_true, ↓reduceIte, htake, hdrop]

/-- A punctuation mark other than a quote is a run on its own. -/
theorem runs_single (c : Char) (hq : c ≠ '"') (h : (LexKind.of c).single = true) (rest : List Char) :
    runs (c :: rest) = (LexKind.of c, [c]) :: runs rest := by
  rw [runs, ite_eq_right_of_eq_false _ _ (eq_false hq)]; simp [h]

/-- A good run is not empty. -/
theorem RunGood.ne_nil {r : LexKind × List Char} (h : RunGood r) : r.2 ≠ [] := by
  rcases h with ⟨_, _, _, hcs⟩ | h
  · simp [hcs]
  · exact h.2.1

/-- The first character of a good run is a quote, for text, or else of its kind. -/
theorem RunGood.head {r : LexKind × List Char} (h : RunGood r) {c : Char} {cs : List Char}
    (hr : r.2 = c :: cs) : c = '"' ∨ LexKind.of c = r.1 := by
  rcases h with ⟨_, _, _, hcs⟩ | h
  · rw [hcs] at hr
    simp only [List.cons_append, List.cons.injEq] at hr
    exact .inl hr.1.symm
  · exact .inr (h.2.2.1 c (by simp [hr]))

/-- Good runs are read back as themselves. -/
theorem runs_good : ∀ rs, Good rs → runs (rs.map (·.2)).flatten = rs
  | [], _ => by simp [runs]
  | (k, cs) :: rest, ⟨hr, hnext, hgood⟩ => by
    rcases hr with ⟨rfl, body, hbody, rfl⟩ | ⟨hkq, hne, hall, hsingle⟩
    · simp only [List.map_cons, List.flatten_cons]
      have : '"' :: body ++ ['"'] ++ (rest.map (·.2)).flatten =
          '"' :: (body ++ '"' :: (rest.map (·.2)).flatten) := by simp
      rw [this, runs_text _ body _ (closeText_body hbody _), runs_good rest hgood]
    · obtain ⟨c, cs', rfl⟩ := List.exists_cons_of_ne_nil hne
      have hc : LexKind.of c = k := hall c (by simp)
      have hcq : c ≠ '"' := by rintro rfl; exact hkq (by rw [← hc, LexKind.of_quote])
      cases hk : k.single
      · simp only [List.map_cons, List.flatten_cons]
        rw [runs_run k hk c cs' _ hcq hc (fun d hd => hall d (by simp [hd]))]
        · rw [runs_good rest hgood]
        · intro d hd
          match rest, hgood, hnext with
          | [], _, _ => simp at hd
          | (k2, cs2) :: rest2, ⟨hr2, _, _⟩, hn =>
            obtain ⟨c2, cs2', rfl⟩ := List.exists_cons_of_ne_nil hr2.ne_nil
            simp only [List.map_cons, List.flatten_cons, List.cons_append, List.head?_cons,
              Option.mem_def, Option.some.injEq] at hd
            subst hd
            rcases hr2.head (c := c2) (cs := cs2') rfl with hq | h2
            · rw [hq, LexKind.of_quote]
              intro hqk; rw [← hqk] at hk; simp [LexKind.single] at hk
            · rw [h2]; exact hn hk (k2, c2 :: cs2') (by simp)
      · have hlen := hsingle hk
        have : cs' = [] := by simpa using hlen
        subst this
        simp only [List.map_cons, List.flatten_cons, List.cons_append, List.nil_append]
        rw [runs_single c hcq (by rw [hc]; exact hk), hc, runs_good rest hgood]

/-- With the previous token a word and the gap empty, the next token is no word. -/
theorem gap_empty_kind (c : FmtCtx) (prev next : Tok) (f : List Tok) (hp : prev.1 = .word)
    (h : gap c prev next f = "") :
    next.1 ≠ .word := by
  intro hn
  unfold gap gapKind ordinaryGap countTypeGap at h
  simp [hp, hn, startsCountType] at h
  repeat' split at h
  all_goals simp_all [Gap.text, lineBreak]

/-- The layout's runs are good when its tokens are. -/
theorem good_afterRuns : ∀ (c : FmtCtx) (prev : Tok) (ts : List Tok), TokGood prev →
    (∀ t ∈ ts, TokGood t) → Good (tokRun prev :: afterRuns c prev ts)
  | _, prev, [], hp, _ => by
    refine ⟨hp.2, ?_, .inr ⟨by simp, by simp, by simp; decide, by simp [LexKind.single]⟩, by simp, trivial⟩
    intro _ n hn
    simp [afterRuns] at hn; subst hn
    exact fun h => hp.1 (by simpa [tokRun] using h.symm)
  | c, prev, next :: rest, hp, hts => by
    have hn : TokGood next := hts next (by simp)
    have ih := good_afterRuns (c.step prev next rest) next rest hn (fun t ht => hts t (by simp [ht]))
    simp only [afterRuns]
    unfold gapRuns
    split
    · rename_i hg
      simp only [List.nil_append]
      refine ⟨hp.2, ?_, ih⟩
      intro hs n hnh
      simp [tokRun] at hnh; subst hnh
      have hw : prev.1 = .word := by
        simp only [tokRun] at hs
        have h1 := hp.1
        cases h : prev.1 <;> simp_all [LexKind.single]
      simpa [tokRun, hw] using gap_empty_kind c prev next rest hw hg
    · rename_i hg
      simp only [List.cons_append, List.nil_append]
      have hws := gap_whitespace c prev next rest
      refine ⟨hp.2, ?_, .inr ⟨by simp, by simpa using hg, hws, by simp [LexKind.single]⟩, ?_, ih⟩
      · intro _ r hr; simp at hr; subst hr; exact fun h => hp.1 h.symm
      · intro _ r hr; simp [tokRun] at hr; subst hr; exact hn.1

theorem good_printRuns (ts : List Tok) (h : ∀ t ∈ ts, TokGood t) : Good (printRuns ts) := by
  cases ts with
  | nil => trivial
  | cons t ts => exact good_afterRuns (FmtCtx.first t) t ts (h t (by simp)) (fun u hu => h u (by simp [hu]))

theorem map_kt_significant (ls : List Lexeme) :
    (significant ls).map (fun l => (l.kind, l.text)) =
      (ls.map (fun l => (l.kind, l.text))).filter (fun t => t.1 != .whitespace) := by
  induction ls with
  | nil => simp [significant]
  | cons l ls ih =>
    simp only [significant] at ih ⊢
    by_cases h : l.kind = .whitespace <;> simp [h, ih]

theorem filter_afterRuns : ∀ (c : FmtCtx) (prev : Tok) (ts : List Tok), (∀ t ∈ ts, t.1 ≠ .whitespace) →
    ((afterRuns c prev ts).map (fun r => (r.1, String.ofList r.2))).filter (fun t => t.1 != .whitespace) = ts
  | _, _, [], _ => by simp [afterRuns]
  | c, prev, next :: rest, h => by
    have hn := h next (by simp)
    simp only [afterRuns, List.map_append, List.filter_append, List.map_cons, List.filter_cons]
    rw [filter_afterRuns _ next rest (fun t ht => h t (by simp [ht]))]
    unfold gapRuns
    split <;> simp [tokRun, hn, String.ofList_toList]

/-- The layout's text lexes back into exactly its tokens. -/
theorem lex_printToks (ts : List Tok) (h : ∀ t ∈ ts, TokGood t) :
    (significant (lex (printToks ts)).1).map (fun l => (l.kind, l.text)) = ts := by
  rw [map_kt_significant, lex, printToks_toList, runs_good _ (good_printRuns ts h), place_kt]
  cases ts with
  | nil => simp [printRuns]
  | cons t ts =>
    have ht := h t (by simp)
    simp only [printRuns, List.map_cons, List.filter_cons]
    rw [filter_afterRuns (FmtCtx.first t) t ts (fun u hu => (h u (by simp [hu])).1)]
    simp [tokRun, ht.1, String.ofList_toList]

/-- The significant tokens of lexemes, by kind and text. -/
abbrev toks (ls : List Lexeme) : List Tok := (significant ls).map fun l => (l.kind, l.text)

theorem parseTokens_ok_inv (ls : List Lexeme) (e : Position) (f : File)
    (h : parseTokens ls e = .ok f) :
    ∃ g r, parseToks (toks ls).toArray = .ok g ∧ f = g.mapPositions r := by
  unfold parseTokens at h
  dsimp only at h
  split at h
  · rename_i g hg
    cases h
    exact ⟨g, _, hg, rfl⟩
  · cases h

theorem parseTokens_ok (ls : List Lexeme) (e : Position) (g : File)
    (h : parseToks (toks ls).toArray = .ok g) : ∃ r, parseTokens ls e = .ok (g.mapPositions r) := by
  unfold parseTokens
  dsimp only
  simp only [toks] at h
  rw [h]
  exact ⟨_, rfl⟩

theorem layout_buildCst (file : File) (ls : List Lexeme) :
    (buildCst file ls).layout = printToks (arrange (toks ls)) := by
  simp [Cst.layout, tokens_buildCst, toks]

/-- Arranging keeps only tokens it was given. -/
theorem mem_arrange (ts : List Tok) (t : Tok) (h : t ∈ arrange ts) : t ∈ ts := by
  unfold arrange at h
  split at h
  · exact mem_groupPlatforms ts t h
  · exact h

/-- What arranging gives: the tokens as they are, or grouped tokens that read and
mean what they meant once both are grouped. -/
theorem arrange_cases (ts : List Tok) :
    arrange ts = ts ∨
      (arrange ts = groupPlatforms ts ∧ groupPlatforms (groupPlatforms ts) = groupPlatforms ts ∧
        ∃ a b, parseToks (groupPlatforms ts).toArray = .ok a ∧ parseToks ts.toArray = .ok b ∧
          a.erase.grouped = b.erase.grouped) := by
  unfold arrange
  split
  · rename_i h
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    obtain ⟨⟨_, hg⟩, hs⟩ := h
    refine .inr ⟨rfl, hg, ?_⟩
    unfold sameOnceGrouped at hs
    split at hs
    · rename_i a b ha hb
      exact ⟨a, b, ha, hb, of_decide_eq_true hs⟩
    · cases hs
  · exact .inl rfl

/-- Arranging arranged tokens changes nothing. -/
theorem arrange_arrange (ts : List Tok) : arrange (arrange ts) = arrange ts := by
  rcases arrange_cases ts with h | ⟨h, hg, _⟩
  · rw [h, h]
  · rw [h]
    unfold arrange
    simp [hg]

-- #region lossless
/-- Lossless: a CST read from text writes back as exactly that text. -/
theorem lossless : Lossless readCst Cst.write := by
  intro text cst h
  unfold readCst at h
  split at h
  · cases h
    rw [Cst.write, tokens_buildCst, lex, place_text, runs_flatten, String.ofList_toList]
  · cases h
-- #endregion lossless

-- #region same-ast
/-- Same AST: `parse` reads through the CST, so this holds by its definition. -/
theorem sameAst : SameAst readCst Cst.toAst := fun _ => rfl
-- #endregion same-ast

/-- What reading text gives: the CST of its lexemes, whose significant tokens the
grammar reads. -/
theorem readCst_ok_inv (text : String) (c : Cst) (h : readCst text = .ok c) :
    (∃ file, c = buildCst file (lex text).1) ∧ ∃ g, parseToks (toks (lex text).1).toArray = .ok g := by
  unfold readCst at h
  split at h
  · rename_i f hf
    cases h
    obtain ⟨g, _, hg, _⟩ := parseTokens_ok_inv _ _ _ hf
    exact ⟨⟨f, rfl⟩, g, hg⟩
  · cases h

/-- Text whose significant tokens the grammar reads is read, into a CST of its
lexemes, whose AST is what the grammar gives, with positions resolved. -/
theorem read_of_toks (text : String) (g : File) (h : parseToks (toks (lex text).1).toArray = .ok g) :
    ∃ file, readCst text = .ok (buildCst file (lex text).1) ∧
      ∃ r, (buildCst file (lex text).1).toAst = g.mapPositions r := by
  obtain ⟨r, hr⟩ := parseTokens_ok (lex text).1 (lex text).2 g h
  refine ⟨g.mapPositions r, by unfold readCst; rw [hr], ?_⟩
  obtain ⟨r', hr'⟩ := parseTokens_ok (buildCst (g.mapPositions r) (lex text).1).tokens
    (buildCst (g.mapPositions r) (lex text).1).endsAt g
    (by rw [tokens_buildCst]; exact h)
  refine ⟨r', ?_⟩
  unfold Cst.toAst
  rw [hr']

/-- The formatted text has the text's significant tokens, arranged. -/
theorem toks_format (text : String) (c : Cst) (h : readCst text = .ok c) :
    toks (lex c.layout).1 = arrange (toks (lex text).1) := by
  obtain ⟨⟨file, rfl⟩, g, hg⟩ := readCst_ok_inv text c h
  rw [layout_buildCst]
  exact lex_printToks _ fun t ht => (lex_toks_good text fun t ht =>
    parseToks_no_quote _ g hg t (by simpa [toks] using ht)) t (mem_arrange _ t ht)

/-- The grammar reads the formatted text's tokens. -/
theorem parse_arrange (text : String) (g : File) (hg : parseToks (toks (lex text).1).toArray = .ok g) :
    ∃ a, parseToks (arrange (toks (lex text).1)).toArray = .ok a ∧ a.erase.grouped = g.erase.grouped := by
  rcases arrange_cases (toks (lex text).1) with h | ⟨h, _, a, b, ha, hb, hab⟩
  · rw [h]; exact ⟨g, hg, rfl⟩
  · rw [h]
    rw [hg] at hb
    cases hb
    exact ⟨a, ha, hab⟩

-- #region meaning-kept
/-- Meaning kept: formatted text reads, and means what the original meant, apart
from positions. -/
theorem meaningKept : MeaningKept format := by
  intro text formatted h
  cases hc : readCst text with
  | error e => simp [format, hc, Except.map] at h
  | ok c =>
    simp [format, hc, Except.map] at h
    subst h
    obtain ⟨_, g, hg⟩ := readCst_ok_inv text c hc
    obtain ⟨file, hread, r, hr⟩ := read_of_toks text g hg
    obtain ⟨a, ha, hag⟩ := parse_arrange text g hg
    have ha' : parseToks (toks (lex c.layout).1).toArray = .ok a := by
      rw [toks_format text c hc]; exact ha
    obtain ⟨file', hread', r', hr'⟩ := read_of_toks c.layout a ha'
    refine ⟨g.mapPositions r, a.mapPositions r', ?_, ?_, ?_⟩
    · simp [parse, hread, Except.map, hr]
    · simp [parse, hread', Except.map, hr']
    · rw [File.erase_mapPositions, File.erase_mapPositions, hag]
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
    obtain ⟨⟨file, hcst⟩, g, hg⟩ := readCst_ok_inv text c hc
    obtain ⟨a, ha, _⟩ := parse_arrange text g hg
    have ha' : parseToks (toks (lex c.layout).1).toArray = .ok a := by
      rw [toks_format text c hc]; exact ha
    obtain ⟨file', hread', _, _⟩ := read_of_toks c.layout a ha'
    simp only [format, hread', Except.map, layout_buildCst]
    rw [toks_format text c hc, arrange_arrange, hcst, layout_buildCst]
-- #endregion idempotent

end ButtermilkText
