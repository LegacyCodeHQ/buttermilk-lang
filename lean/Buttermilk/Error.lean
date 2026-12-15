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
  deriving DecidableEq, Repr

/-- How an ID is written, such as `P3`. -/
def ErrorId.code : ErrorId → String
  | .P1 => "P1"
  | .P2 => "P2"
  | .P3 => "P3"
  | .P4 => "P4"
-- #endregion error-id

-- #region position
/-- A place in the text: its line and column, both counted from 1. -/
structure Position where
  line : Nat
  column : Nat
  deriving DecidableEq, Repr
-- #endregion position

-- #region found
/-- What is at an error's position. -/
inductive Found where
  /-- A word or symbol, as written. -/
  | text (written : String)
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
    | .endOfFile => "end of file"
  s!"error[{e.id.code}]: {e.message}\n" ++
  s!"  at {e.position.line}:{e.position.column}\n" ++
  s!"  found: {found}\n" ++
  s!"  write: {e.fix}"
-- #endregion render

end Buttermilk
