import Buttermilk.Position

/-!
# Lexing

Text to runs: words, punctuation and whitespace, each with where it starts. Every
character belongs to exactly one run, so joining the runs gives the text back.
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
  /-- `+` -/
  | plus
  /-- `-` -/
  | minus
  /-- `.` -/
  | dot
  /-- `{` -/
  | openBrace
  /-- `}` -/
  | closeBrace
  /-- A run of spaces, tabs and line breaks. -/
  | whitespace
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
  else if c == '+' then .plus
  else if c == '-' then .minus
  else if c == '.' then .dot
  else if c == '{' then .openBrace
  else if c == '}' then .closeBrace
  else if c.isWhitespace then .whitespace
  else .word

/-- Whether runs of this kind are one character each: punctuation. -/
def LexKind.single : LexKind → Bool
  | .word | .whitespace => false
  | _ => true

/-- The position after a character. -/
def _root_.Buttermilk.Position.after (here : Position) (c : Char) : Position :=
  if c == '\n' then { line := here.line + 1, column := 1 }
  else { here with column := here.column + 1 }

/-- Split characters into runs: each punctuation mark on its own, and maximal runs of
word characters and of whitespace. -/
def runs : List Char → List (LexKind × List Char)
  | [] => []
  | c :: cs =>
    if (LexKind.of c).single then (LexKind.of c, [c]) :: runs cs
    else
      let same := fun d => LexKind.of d == LexKind.of c
      (LexKind.of c, c :: cs.takeWhile same) :: runs (cs.dropWhile same)
termination_by cs => cs.length
decreasing_by
  all_goals simp_wf
  all_goals
    have := (List.dropWhile_sublist (l := cs) (p := fun d => LexKind.of d == LexKind.of c)).length_le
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
