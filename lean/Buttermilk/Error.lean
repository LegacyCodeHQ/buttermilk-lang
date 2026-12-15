import Buttermilk.Position

/-!
# Errors

Every error is typed data: a stable ID, a position, what was found there, and what
to write instead (notebook: reference/errors). Text is one way of printing it.
-/

namespace Buttermilk

-- #region error-id
/-- An error's stable ID. An ID is never reused or renamed. -/
inductive ErrorId where
  /-- Expected `type`. -/
  | P1
  /-- Expected the type's name after `type`. -/
  | P2
  /-- Expected `:` after the type's name. -/
  | P3
  /-- Expected what follows `:`: what a type is stored as, or a value's type. -/
  | P4
  /-- Expected `=` after a value's type. -/
  | P5
  /-- Expected a value. -/
  | P6
  /-- Expected a part's name. -/
  | P7
  /-- Expected `:` or `=` after a part's name, or its type. -/
  | P8
  /-- Expected `,` or `)` after a part. -/
  | P9
  /-- Expected a choice after `|`. -/
  | P10
  /-- A keyword used as a name. -/
  | P11
  /-- The representation must be a primitive. -/
  | T1
  /-- A type name starts with an uppercase ASCII letter, then has only ASCII letters
  and digits. -/
  | T3
  /-- No two types have the same name. -/
  | T4
  /-- A primitive appears only as the whole representation of a single-value type. -/
  | T2
  /-- No two parts of a type have the same name. -/
  | T5
  /-- A part name starts lowercase, then has only ASCII letters and digits. -/
  | T6
  /-- A tag starts lowercase, then has only ASCII letters and digits. -/
  | T7
  /-- No two choices of a type have the same tag. -/
  | T8
  /-- Every type has at least one value that can be written. -/
  | T9
  /-- A part's type must be declared. -/
  | T10
  /-- A type with choices has at least two. -/
  | T11
  /-- A value name starts lowercase, then has only ASCII letters and digits. -/
  | V1
  /-- No two values have the same name. -/
  | V2
  /-- A value gives exactly its type's parts, each once, in the declared order. -/
  | V3
  /-- A value's type must be declared. -/
  | V4
  /-- A value must fit its type. -/
  | V5
  deriving DecidableEq, Repr

/-- How an ID is written, such as `P3`. -/
def ErrorId.code : ErrorId → String
  | .P1 => "P1"
  | .P2 => "P2"
  | .P3 => "P3"
  | .P4 => "P4"
  | .P5 => "P5"
  | .P6 => "P6"
  | .P7 => "P7"
  | .P8 => "P8"
  | .P9 => "P9"
  | .P10 => "P10"
  | .P11 => "P11"
  | .T1 => "T1"
  | .T3 => "T3"
  | .T4 => "T4"
  | .T2 => "T2"
  | .T5 => "T5"
  | .T6 => "T6"
  | .T7 => "T7"
  | .T8 => "T8"
  | .T9 => "T9"
  | .T10 => "T10"
  | .T11 => "T11"
  | .V1 => "V1"
  | .V2 => "V2"
  | .V3 => "V3"
  | .V4 => "V4"
  | .V5 => "V5"
-- #endregion error-id

-- #region found
/-- What is at an error's position. -/
inductive Found where
  /-- A word or symbol, as written. -/
  | text (written : String)
  /-- One character within a word, such as `é` in `Célsius`. -/
  | within (character : Char) (word : String)
  /-- Nothing: the text ended. -/
  | endOfFile
  deriving DecidableEq, Repr
-- #endregion found

-- #region error
/-- An error, as data. -/
structure Error where
  id : ErrorId
  /-- What went wrong, in a few words. -/
  message : String
  position : Position
  found : Found
  /-- What to write instead. -/
  fix : String
  deriving DecidableEq, Repr
-- #endregion error

-- #region render
/-- An error printed as text:

```
error[P3]: expected `:` after the type's name
  at 1:14
  found: `u8`
  write: type Celsius: u8
```
-/
def Error.render (e : Error) : String :=
  let found := match e.found with
    | .text written => s!"`{written}`"
    | .within character word => s!"`{character}` in `{word}`"
    | .endOfFile => "end of file"
  s!"error[{e.id.code}]: {e.message}\n" ++
  s!"  at {e.position.line}:{e.position.column}\n" ++
  s!"  found: {found}\n" ++
  s!"  write: {e.fix}"
-- #endregion render

end Buttermilk
