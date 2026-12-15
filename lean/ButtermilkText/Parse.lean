import Buttermilk.File
import Buttermilk.Error

/-!
# Reading a file

Text to a `File` (notebook: reference/types). The parser reads only the shape
`type Name: representation`; whether a name or representation is allowed is the
checker's to decide. When the text does not have that shape, the parser gives a
typed error (notebook: reference/errors).
-/

namespace ButtermilkText

open Buttermilk

-- #region token
/-- A piece of text the parser reads. -/
inductive TokenKind where
  /-- A run of characters other than whitespace and `:`. -/
  | word (text : String)
  /-- `:` -/
  | colon
  deriving DecidableEq, Repr

/-- A token and where it starts. -/
structure Token where
  kind : TokenKind
  position : Position
  deriving DecidableEq, Repr

/-- How a token is written. -/
def TokenKind.written : TokenKind → String
  | .word text => text
  | .colon => ":"
-- #endregion token

-- #region tokenize
/-- Split text into words and colons, each with its position. Whitespace separates
words and is dropped. Also gives the position just after the text. -/
def tokenize (text : String) : List Token × Position :=
  -- `word` holds the current word's characters, newest first, and where it began.
  let rec go : List Char → Position → List Char → Position → List Token × Position
    | [], here, [], _ => ([], here)
    | [], here, word, start => ([⟨.word (String.ofList word.reverse), start⟩], here)
    | c :: cs, here, word, start =>
      let next :=
        if c == '\n' then { line := here.line + 1, column := 1 }
        else { here with column := here.column + 1 }
      if c == ':' || c.isWhitespace then
        -- The text after a separator is read once, only here.
        let (rest, done) := go cs next [] next
        let rest := if c == ':' then ⟨.colon, here⟩ :: rest else rest
        if word.isEmpty then (rest, done)
        else (⟨.word (String.ofList word.reverse), start⟩ :: rest, done)
      else go cs next (c :: word) (if word.isEmpty then here else start)
  let first : Position := { line := 1, column := 1 }
  go text.toList first [] first
-- #endregion tokenize

-- #region parse
/-- What the next token is, for an error. -/
def foundAt (tokens : List Token) (endOfText : Position) : Position × Found :=
  match tokens with
  | t :: _ => (t.position, .text t.kind.written)
  | [] => (endOfText, .endOfFile)

/-- An error at the next token. -/
def errorAt (id : ErrorId) (message fix : String) (tokens : List Token)
    (endOfText : Position) : Error :=
  let (position, found) := foundAt tokens endOfText
  { id, message, position, found, fix }

/-- Read declarations from tokens: each is `type`, a name, `:`, and a representation. -/
def parseDecls (endOfText : Position) : List Token → Except Error (List TypeDecl)
  | [] => .ok []
  | ⟨.word "type", _⟩ :: ⟨.word name, namePosition⟩ :: ⟨.colon, _⟩ ::
      ⟨.word representation, representationPosition⟩ :: rest => do
    let decls ← parseDecls endOfText rest
    .ok ({ name, namePosition, representation, representationPosition } :: decls)
  | ⟨.word "type", _⟩ :: ⟨.word name, _⟩ :: ⟨.colon, _⟩ :: rest =>
    .error (errorAt .P4 "expected the representation after `:`"
      s!"type {name}: u8" rest endOfText)
  | ⟨.word "type", _⟩ :: ⟨.word name, _⟩ :: rest =>
    let representation := match rest with
      | ⟨.word w, _⟩ :: _ => w
      | _ => "u8"
    .error (errorAt .P3 "expected `:` after the type's name"
      s!"type {name}: {representation}" rest endOfText)
  | ⟨.word "type", _⟩ :: rest =>
    .error (errorAt .P2 "expected the type's name after `type`"
      "type Celsius: u8" rest endOfText)
  | tokens =>
    .error (errorAt .P1 "expected `type`" "type Celsius: u8" tokens endOfText)

/-- Read a file's text into its declarations. -/
def parse (text : String) : Except Error File := do
  let (tokens, endOfText) := tokenize text
  .ok { decls := ← parseDecls endOfText tokens }
-- #endregion parse

end ButtermilkText
