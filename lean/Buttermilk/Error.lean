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
  /-- Expected the representation after `:`. -/
  | P4
  /-- The representation must be a primitive. -/
  | T1
  /-- A type name starts with an uppercase ASCII letter, then has only ASCII letters
  and digits. -/
  | T3
  /-- No two types have the same name. -/
  | T4
  deriving DecidableEq, Repr

/-- How an ID is written, such as `P3`. -/
def ErrorId.code : ErrorId → String
  | .P1 => "P1"
  | .P2 => "P2"
  | .P3 => "P3"
  | .P4 => "P4"
  | .T1 => "T1"
  | .T3 => "T3"
  | .T4 => "T4"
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
