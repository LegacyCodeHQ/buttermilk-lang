import Buttermilk.File

/-!
# Reading a file

Text to a `File` (notebook: reference/types). The parser reads only the shape
`type Name: representation`; whether a name or representation is allowed is the
checker's to decide.
-/

namespace ButtermilkText

open Buttermilk

/-- Why the text could not be read as a file. -/
structure ParseError where
  message : String
  deriving Repr

-- #region token
/-- A piece of text the parser reads. -/
inductive Token where
  /-- A run of characters other than whitespace and `:`. -/
  | word (text : String)
  /-- `:` -/
  | colon
  deriving DecidableEq, Repr
-- #endregion token

-- #region tokenize
/-- Split text into words and colons. Whitespace separates words and is dropped. -/
def tokenize (text : String) : List Token :=
  let rec go : List Char → List Char → List Token
    | [], [] => []
    | [], word => [.word (String.ofList word.reverse)]
    | c :: cs, word =>
      if c == ':' || c.isWhitespace then
        -- The text after a separator is read once, only here.
        let rest := if c == ':' then .colon :: go cs [] else go cs []
        if word.isEmpty then rest else .word (String.ofList word.reverse) :: rest
      else go cs (c :: word)
  go text.toList []
-- #endregion tokenize

-- #region parse
/-- Read declarations from tokens: each is `type`, a name, `:`, and a representation. -/
def parseDecls : List Token → Except ParseError (List TypeDecl)
  | [] => .ok []
  | .word "type" :: .word name :: .colon :: .word representation :: rest => do
    let decls ← parseDecls rest
    .ok ({ name, representation } :: decls)
  | .word "type" :: .word _ :: .colon :: _ =>
    .error ⟨"expected the representation after `:`"⟩
  | .word "type" :: .word _ :: _ =>
    .error ⟨"expected `:` after the type's name"⟩
  | .word "type" :: _ =>
    .error ⟨"expected the type's name after `type`"⟩
  | _ =>
    .error ⟨"expected `type`"⟩

/-- Read a file's text into its declarations. -/
def parse (text : String) : Except ParseError File := do
  .ok { decls := ← parseDecls (tokenize text) }
-- #endregion parse

end ButtermilkText
