import ButtermilkText.Cst
import Buttermilk.Error

/-!
# Reading text into a CST

Text to a concrete syntax tree that keeps every character, whitespace included
(notebook: reference/formatting). It reads the same shape as `parse`,
`type Name: representation`, and refuses text with the same errors.

Reading is in two passes. `lex` splits the text into runs: words, colons and
whitespace, each with its position, so that joining them gives the text back.
`readCst` then reads declarations from those runs one at a time.
-/

namespace ButtermilkText

open Buttermilk

-- #region lex
/-- What a run of text is, before it is read as part of a declaration. -/
inductive LexKind where
  /-- A run of characters other than whitespace and `:`. -/
  | word
  /-- `:` -/
  | colon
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
  if c == ':' then .colon else if c.isWhitespace then .whitespace else .word

/-- The position after a character. -/
def _root_.Buttermilk.Position.after (here : Position) (c : Char) : Position :=
  if c == '\n' then { line := here.line + 1, column := 1 }
  else { here with column := here.column + 1 }

/-- Split characters into maximal runs of one kind. A colon is a run on its own. -/
def runs : List Char → List (LexKind × List Char)
  | [] => []
  | c :: cs =>
    if LexKind.of c == .colon then (.colon, [c]) :: runs cs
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
the text. Every character belongs to exactly one run. -/
def lex (text : String) : List Lexeme × Position :=
  place { line := 1, column := 1 } (runs text.toList)
-- #endregion lex

-- #region read-cst
/-- What `readCst` expects next. -/
inductive Expect where
  /-- `type`, or the end of the text. -/
  | typeKeyword
  /-- The name after `type`. -/
  | name
  /-- `:` after the name. -/
  | colon (name : String)
  /-- The representation after `:`. -/
  | representation (name : String)

/-- What is at a lexeme, for an error. -/
def Lexeme.found (l : Lexeme) : Found := .text l.text

/-- Read declarations from runs, one run at a time. `file` holds the file's children
so far and `decl` the declaration being read, both newest first. -/
def readItems (endOfText : Position) :
    List Lexeme → Expect → List Cst → List Cst → Except Error (List Cst)
  | [], .typeKeyword, file, _ => .ok file.reverse
  | [], .name, _, _ =>
    .error { id := .P2, message := "expected the type's name after `type`",
             position := endOfText, found := .endOfFile, fix := "type Celsius: u8" }
  | [], .colon name, _, _ =>
    .error { id := .P3, message := "expected `:` after the type's name",
             position := endOfText, found := .endOfFile, fix := s!"type {name}: u8" }
  | [], .representation name, _, _ =>
    .error { id := .P4, message := "expected the representation after `:`",
             position := endOfText, found := .endOfFile, fix := s!"type {name}: u8" }
  | l :: rest, expect, file, decl =>
    let token (kind : SyntaxKind) : Cst := .token kind l.text l.position
    match l.kind, expect with
    -- Whitespace between declarations belongs to the file; within one, to it.
    | .whitespace, .typeKeyword => readItems endOfText rest .typeKeyword (token .whitespace :: file) decl
    | .whitespace, e => readItems endOfText rest e file (token .whitespace :: decl)
    | .word, .typeKeyword =>
      if l.text == "type" then readItems endOfText rest .name file [token .typeKeyword]
      else .error { id := .P1, message := "expected `type`", position := l.position,
                    found := l.found, fix := "type Celsius: u8" }
    | .colon, .typeKeyword =>
      .error { id := .P1, message := "expected `type`", position := l.position,
               found := l.found, fix := "type Celsius: u8" }
    | .word, .name => readItems endOfText rest (.colon l.text) file (token .name :: decl)
    | .colon, .name =>
      .error { id := .P2, message := "expected the type's name after `type`",
               position := l.position, found := l.found, fix := "type Celsius: u8" }
    | .colon, .colon name => readItems endOfText rest (.representation name) file (token .colon :: decl)
    | .word, .colon name =>
      .error { id := .P3, message := "expected `:` after the type's name",
               position := l.position, found := l.found, fix := s!"type {name}: {l.text}" }
    | .word, .representation _ =>
      let node := Cst.node .typeDecl (token .representation :: decl).reverse
      readItems endOfText rest .typeKeyword (node :: file) []
    | .colon, .representation name =>
      .error { id := .P4, message := "expected the representation after `:`",
               position := l.position, found := l.found, fix := s!"type {name}: u8" }

/-- Read a file's text into its CST, or the first reading error. -/
def readCst (text : String) : Except Error Cst :=
  let (lexemes, endOfText) := lex text
  (readItems endOfText lexemes .typeKeyword [] []).map (Cst.node .file)
-- #endregion read-cst

end ButtermilkText
