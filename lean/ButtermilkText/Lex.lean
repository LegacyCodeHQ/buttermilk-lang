import Buttermilk.Position

/-!
# Lexing

Text to runs: words, punctuation, text literals and whitespace, each with where it
starts. Every character belongs to exactly one run, so joining the runs gives the
text back.
-/

namespace ButtermilkText

open Buttermilk

-- #region lex
/-- What a run of text is. -/
inductive LexKind where
  /-- A run of characters that are not whitespace or punctuation: a name, a keyword
  or a number. -/
  | word
  /-- `:` -/
  | colon
  /-- `,` -/
  | comma
  /-- `(` -/
  | openParen
  /-- `)` -/
  | closeParen
  /-- `|` -/
  | bar
  /-- `=` -/
  | equals
  /-- `!` in `!=`. -/
  | bang
  /-- `+` -/
  | plus
  /-- `-` -/
  | minus
  | slash
  | star
  /-- `.` -/
  | dot
  /-- `{` -/
  | openBrace
  /-- `}` -/
  | closeBrace
  /-- `[` -/
  | openBracket
  /-- `]` -/
  | closeBracket
  /-- `<` -/
  | less
  /-- `>` -/
  | greater
  /-- A run of spaces, tabs and line breaks. -/
  | whitespace
  /-- A text literal, `"hello"`: from a quote to the next quote that no `\` escapes,
  on one line (notebook: primitives/strings). -/
  | text
  /-- A quote that no quote closes on its line: not text, and an error (P25). -/
  | quote
  deriving DecidableEq, Repr

/-- A run of text, its kind, and where it starts. -/
structure Lexeme where
  kind : LexKind
  text : String
  position : Position
  deriving DecidableEq, Repr

/-- The kind of run a character belongs to. -/
def LexKind.of (c : Char) : LexKind :=
  if c == ':' then .colon
  else if c == ',' then .comma
  else if c == '(' then .openParen
  else if c == ')' then .closeParen
  else if c == '|' then .bar
  else if c == '=' then .equals
  else if c == '!' then .bang
  else if c == '+' then .plus
  else if c == '-' then .minus
  else if c == '/' then .slash
  else if c == '*' then .star
  else if c == '.' then .dot
  else if c == '{' then .openBrace
  else if c == '}' then .closeBrace
  else if c == '[' then .openBracket
  else if c == ']' then .closeBracket
  else if c == '<' then .less
  else if c == '>' then .greater
  else if c == '"' then .quote
  else if c.isWhitespace then .whitespace
  else .word

/-- Whether a run of this kind ends by itself, whatever follows: punctuation, one
character each, and text, at its closing quote. Words and whitespace go on while
the next character is of their kind. -/
def LexKind.single : LexKind → Bool
  | .word | .whitespace => false
  | _ => true

/-- A text literal's body, between its quotes: no quote and no line break, and a
`\\` always with the character after it, which is no line break. -/
inductive TextBody : List Char → Prop where
  | nil : TextBody []
  | char {c : Char} {cs : List Char} :
      c ≠ '"' → c ≠ '\n' → c ≠ '\\' → TextBody cs → TextBody (c :: cs)
  | escape {d : Char} {cs : List Char} : d ≠ '\n' → TextBody cs → TextBody ('\\' :: d :: cs)

/-- The rest of a text literal after its opening quote: its body, up to the quote
that closes it, and what follows that quote; none when no quote closes it on its
line. `\\` and the character after it are always in the body, so `\\"` does not
close it. -/
def closeText : List Char → Option (List Char × List Char)
  | [] => none
  | c :: cs =>
    if c = '"' then some ([], cs)
    else if c = '\n' then none
    else if c = '\\' then
      match cs with
      | [] => none
      | d :: rest => if d = '\n' then none else (closeText rest).map fun (b, r) => (c :: d :: b, r)
    else (closeText cs).map fun (b, r) => (c :: b, r)

/-- What `closeText` gives is a body, then the closing quote, then the rest. -/
theorem closeText_some : ∀ (cs body rest : List Char), closeText cs = some (body, rest) →
    TextBody body ∧ cs = body ++ '"' :: rest
  | [], _, _, h => by simp [closeText] at h
  | c :: cs, body, rest, h => by
    unfold closeText at h
    by_cases hq : c = '"'
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hq)] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨.nil, by simp [hq]⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hq)] at h
      by_cases hn : c = '\n'
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hn)] at h; cases h
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hn)] at h
        by_cases hb : c = '\\'
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] at h
          match cs, h with
          | [], h => cases h
          | d :: r, h =>
            by_cases hd : d = '\n'
            · simp only [hd, ↓reduceIte] at h; cases h
            · simp only [hd, ↓reduceIte] at h
              cases hc : closeText r with
              | none => rw [hc] at h; cases h
              | some p =>
                obtain ⟨b, r'⟩ := p
                rw [hc] at h
                simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨hbody, hsplit⟩ := closeText_some r b r' hc
                subst hb
                exact ⟨.escape hd hbody, by simp [hsplit]⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)] at h
          cases hc : closeText cs with
          | none => rw [hc] at h; cases h
          | some p =>
            obtain ⟨b, r'⟩ := p
            rw [hc] at h
            simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            obtain ⟨hbody, hsplit⟩ := closeText_some cs b r' hc
            exact ⟨.char hq hn hb hbody, by simp [hsplit]⟩

/-- A body, then a quote: `closeText` closes the text at that quote. -/
theorem closeText_body : ∀ {body : List Char}, TextBody body → ∀ rest : List Char,
    closeText (body ++ '"' :: rest) = some (body, rest)
  | _, .nil, rest => by unfold closeText; simp
  | _, @TextBody.char c cs hq hn hb h, rest => by
    simp only [List.cons_append]
    unfold closeText
    rw [ite_eq_right_of_eq_false _ _ (eq_false hq), ite_eq_right_of_eq_false _ _ (eq_false hn), ite_eq_right_of_eq_false _ _ (eq_false hb), closeText_body h rest]
    rfl
  | _, @TextBody.escape d cs hd h, rest => by
    simp only [List.cons_append]
    unfold closeText
    have h1 : ('\\' : Char) ≠ '"' := by decide
    have h2 : ('\\' : Char) ≠ '\n' := by decide
    rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    simp only [hd, ↓reduceIte, closeText_body h rest]
    rfl

/-- The position after a character. -/
def _root_.Buttermilk.Position.after (here : Position) (c : Char) : Position :=
  if c == '\n' then { line := here.line + 1, column := 1 }
  else { here with column := here.column + 1 }

/-- Split characters into runs: a text literal from its quote to the quote that
closes it, each punctuation mark on its own, a quote no quote closes on its own,
and maximal runs of word characters and of whitespace. -/
def runs : List Char → List (LexKind × List Char)
  | [] => []
  | c :: cs =>
    if c = '"' then
      match h : closeText cs with
      | some (body, rest) => (.text, c :: body ++ ['"']) :: runs rest
      | none => (.quote, [c]) :: runs cs
    else if (LexKind.of c).single then (LexKind.of c, [c]) :: runs cs
    else
      let same := fun d => LexKind.of d == LexKind.of c
      (LexKind.of c, c :: cs.takeWhile same) :: runs (cs.dropWhile same)
termination_by cs => cs.length
decreasing_by
  all_goals simp_wf
  · have := (closeText_some _ _ _ h).2
    subst this
    simp
    omega
  · have := (List.dropWhile_sublist (l := cs) (p := fun d => LexKind.of d == LexKind.of c)).length_le
    omega

/-- Give each run its position, and give the position just after the last run. -/
def place : Position → List (LexKind × List Char) → List Lexeme × Position
  | here, [] => ([], here)
  | here, (kind, chars) :: rest =>
    let (lexemes, done) := place (chars.foldl Position.after here) rest
    (⟨kind, String.ofList chars, here⟩ :: lexemes, done)

/-- Split text into runs, each with its position, and give the position just after
the text. -/
def lex (text : String) : List Lexeme × Position :=
  place { line := 1, column := 1 } (runs text.toList)
-- #endregion lex

end ButtermilkText
