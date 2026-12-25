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
  /-- Expected an operation, `+` or `-`. -/
  | P12
  /-- Expected a parameter's name. -/
  | P13
  /-- Expected `,` or `)` in an operation's parameters. -/
  | P14
  /-- Expected `=` after an operation's parameters. -/
  | P15
  /-- Expected a part's name after `.`. -/
  | P16
  /-- Expected `()` after a function's name. -/
  | P17
  /-- Expected `{`, a contract, `,` or `}` in a function's needs. -/
  | P18
  /-- Expected `{` to start a function's body. -/
  | P19
  /-- Expected a step: `let`, a call such as `Console.print(a)`, or `return`. -/
  | P20
  /-- Expected `.`, an operation, `(` or `)` in a call. -/
  | P21
  /-- Expected `}` after `return` and its value. -/
  | P22
  /-- Expected `{`, `fn` or `}` in a contract. -/
  | P23
  /-- A `\\` that starts no escape in a text literal. -/
  | P24
  /-- A text literal with no closing `"` on its line. -/
  | P25
  /-- Expected `in`, `out` or `in out`, then `type`, after `platform`. -/
  | P26
  /-- Expected `,` or `)` after a value in a call. -/
  | P27
  /-- Expected `let` or a call to an entry point in a test. -/
  | P28
  /-- Expected `,` or `]` in a list. -/
  | P29
  /-- Expected `<`, a type and `>` after `list`. -/
  | P30
  /-- Imports come before every declaration. -/
  | P32
  /-- An import names a file, then the names it takes in braces. -/
  | P33
  /-- Expected the name, braces, tag, or arrow of a match. -/
  | P35
  | P36
  | P34
  /-- A match is readable while its checker is under development. -/
  | MA0
  /-- The matched name must have a type with choices. -/
  | MA1
  /-- The arms must cover each choice exactly once. -/
  | MA2
  | R0
  | R1
  | R2
  | R3
  | IF0
  | FO0
  | FO1
  | FO2
  | IF1

  /-- Malformed or repeated function clause. -/
  | P31
  /-- A malformed `promises` or `assumes` of a platform's operation. -/
  | P37
  /-- `promises` or `assumes` on a function, not a platform's operation. -/
  | P38
  /-- `unwraps` after `requires` or `ensures`. -/
  | P39
  /-- Parentheses around something other than one operation. -/
  | P40
  /-- A contract needs one integer input and an integer result on a pure function. -/
  | K1
  /-- Wrong subject for a predicate. -/
  | K2
  /-- The comparison bound is outside the integer range. -/
  | K3
  /-- The argument does not establish the precondition. -/
  | K4
  /-- The result does not establish the postcondition. -/
  | K5
  /-- Subtraction may overflow. -/
  | K6
  /-- A conditional guarantee restates the body: `result` equals a value the body
  itself returns. -/
  | K7
  /-- A conversion into a type with a range is not proved to land in it. -/
  | K8
  /-- A fold does not keep the tag its guarantee says it keeps. -/
  | K9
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
  | T12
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
  /-- A copy, `(m with day = 12)`, changes some parts of a value of the expected type. -/
  | V6
  /-- An `op` line names a declared type. -/
  | O1
  /-- The short form is for a type stored as a primitive, the defined form for a type
  with parts; a type with choices has no operations yet. -/
  | O2
  /-- A type declares each operation at most once. -/
  | O3
  /-- `+` or `-` is used only on a type that declares it. -/
  | O4
  /-- Parameter names start lowercase, differ, and are no top-level value's name. -/
  | O5
  /-- A name in a value is a declared value, or a parameter in an `op` body. -/
  | O6
  /-- A part access names a part of the value's type. -/
  | O7
  /-- A value or operation does not depend on itself. -/
  | O8
  /-- A name or part has the type its context expects. -/
  | O9
  | O10
  | O11
  /-- The only function is `main`. -/
  | M1
  /-- A file has at most one `main`. -/
  | M2
  /-- `main` returns `ExitCode`. -/
  | M3
  /-- A need, or a call, names a service: `Console` is the only one. -/
  | M4
  /-- A function needs each service once. -/
  | M5
  /-- A call uses a service the function needs. -/
  | M6
  /-- A function uses every service it needs. -/
  | M7
  /-- A call names an operation of its service: `print` is the only one. -/
  | M8
  /-- `Console.print` takes a name or a part of one. -/
  | M9
  /-- A value in `main` is used only after it is declared. -/
  | M10
  /-- `main` declares each value once. -/
  | M11
  /-- A type does not take a built-in name: `ExitCode`. -/
  | M12
  /-- A file name is snake_case: it starts with a lowercase letter, then has only
  lowercase letters, digits and `_`. -/
  | N1
  /-- A type is used. -/
  | U1
  /-- A type's choice is used: some value is written with its tag. -/
  | U2
  /-- A part is read. -/
  | U3
  /-- A value is used. -/
  | U4
  /-- An operation is used. -/
  | U5
  /-- A value `main` declares is used by a later step or its `return`. -/
  | U6
  /-- A parameter is used by the result, unless it is `_`. -/
  | U7
  /-- A contract is needed. -/
  | U8
  /-- An operation of a contract is called. -/
  | U9
  /-- A contract's name is not a type's, another contract's, or `ExitCode`. -/
  | C1
  /-- A contract names each operation once. -/
  | C2
  /-- An operation names each parameter once. -/
  | C3
  /-- An operation returns `unit`. -/
  | C4
  /-- A parameter's type is `any`, or a type the file declares. -/
  | C5
  /-- A platform declares a type or an operation. -/
  | C6
  /-- A promise reads only the operation's parameters, its platform's queries and
  values of the types it compares. -/
  | C7
  /-- A promise reads one of its platform's queries, or nothing could check it. -/
  | C8
  /-- An assumption says something. -/
  | C9
  /-- `any` is only a contract operation's parameter's type. -/
  | B3
  /-- `unit` is only a contract operation's result. -/
  | B4
  /-- Buttermilk does not make a value of an `in` type. -/
  | B2
  /-- A function other than an entry point takes at least one parameter. -/
  | F1
  /-- A function names each parameter once. -/
  | F2
  /-- A parameter's type and a function's result are declared types. -/
  | F3
  /-- Only an entry point has `needs`. -/
  | F4
  /-- A call names a declared function that is no entry point. -/
  | F5
  /-- A call gives one value for each parameter. -/
  | F6
  /-- No two functions, nor a function and a value, have the same name. -/
  | F7
  /-- A type's function belongs to a type the program declares, not a platform's. -/
  | F8
  /-- A type's function is not an entry point. -/
  | F9
  /-- No type's function shares a name with one of its type's parts. -/
  | F10
  /-- A call with a dot names a function of the value's type. -/
  | F11
  /-- A type's function is called on a value whose type is known. -/
  | F12
  /-- `main` is an entry point. -/
  | M14
  /-- `main` asks no platform for a value. -/
  | M15
  /-- A call's answer is taken, or dropped with `let _`. -/
  | M16
  /-- A function is an entry point, or something calls it. -/
  | U10
  /-- A function's parameter is read by its body. -/
  | U11
  /-- A test's answer is given to a call. -/
  | U12
  /-- A program has an entry point. -/
  | U13
  /-- A file uses every name it imports. -/
  | U14
  /-- A typed count has a declared integer result that holds the known length. -/
  | L6
  /-- A list literal must fit the declared length range. -/
  | L7
  /-- Appending to a bounded list requires a proof of room. -/
  | L8
  /-- A bounded append with evidence needs the function body checker. -/
  | L9
  /-- A nonempty conversion must have a witness and preserve the list type’s restrictions. -/
  | L11
  | L10
  /-- An import names a file that exists. -/
  | I1
  /-- An import takes names the file declares and gives. -/
  | I2
  /-- A name is declared once in a program, and taken once in a file. -/
  | I3
  /-- A file uses only what it declares or imports. -/
  | I4
  /-- Every imported file is valid. -/
  | I5
  /-- Imports form no cycle. -/
  | I6
  /-- A list's items are of a declared type. -/
  | L1
  /-- A one-or-more list is not empty. -/
  | L2
  /-- Only a list type is written in brackets. -/
  | L3
  /-- Only a one-or-more list has `first`. -/
  | L4
  /-- No two tests have the same name. -/
  | X1
  /-- A test calls one entry point. -/
  | X2
  /-- A test does not call `main`. -/
  | X3
  /-- A call in a test has an answer. -/
  | X4
  /-- Only an operation that returns a value takes an answer. -/
  | X5
  /-- A call has one answer in a test. -/
  | X6
  /-- `unwraps` names a declared type stored as `int` or `long`, once. -/
  | W1
  /-- A conversion names a type its function unwraps. -/
  | W2
  /-- Inside a conversion, a value's type is unwrapped and stored as the conversion's primitive. -/
  | W3
  /-- Only numbers, arithmetic, names, parts, calls and conversions are inside a conversion. -/
  | W4
  /-- A conversion is in a function body. -/
  | W5
  /-- A type `unwraps` names is used. -/
  | U15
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
  | .P12 => "P12"
  | .P13 => "P13"
  | .P14 => "P14"
  | .P15 => "P15"
  | .P16 => "P16"
  | .P17 => "P17"
  | .P18 => "P18"
  | .P19 => "P19"
  | .P20 => "P20"
  | .P21 => "P21"
  | .P22 => "P22"
  | .P23 => "P23"
  | .P24 => "P24"
  | .P25 => "P25"
  | .P26 => "P26"
  | .P27 => "P27"
  | .P28 => "P28"
  | .P29 => "P29"
  | .P30 => "P30"
  | .P32 => "P32"
  | .P33 => "P33"
  | .P35 => "P35"
  | .P36 => "P36"
  | .P34 => "P34"
  | .P37 => "P37"
  | .P38 => "P38"
  | .P39 => "P39"
  | .P40 => "P40"
  | .MA0 => "MA0"
  | .MA1 => "MA1"
  | .MA2 => "MA2"
  | .R0 => "R0"
  | .R1 => "R1"
  | .R2 => "R2"
  | .R3 => "R3"
  | .IF0 => "IF0"
  | .FO0 => "FO0"
  | .FO1 => "FO1"
  | .FO2 => "FO2"
  | .IF1 => "IF1"

  | .P31 => "P31"
  | .K1 => "K1"
  | .K2 => "K2"
  | .K3 => "K3"
  | .K4 => "K4"
  | .K5 => "K5"
  | .K6 => "K6"
  | .K7 => "K7"
  | .K8 => "K8"
  | .K9 => "K9"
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
  | .T12 => "T12"
  | .V1 => "V1"
  | .V2 => "V2"
  | .V3 => "V3"
  | .V4 => "V4"
  | .V5 => "V5"
  | .V6 => "V6"
  | .O1 => "O1"
  | .O2 => "O2"
  | .O3 => "O3"
  | .O4 => "O4"
  | .O5 => "O5"
  | .O6 => "O6"
  | .O7 => "O7"
  | .O8 => "O8"
  | .O9 => "O9"
  | .O10 => "O10"
  | .O11 => "O11"
  | .M1 => "M1"
  | .M2 => "M2"
  | .M3 => "M3"
  | .M4 => "M4"
  | .M5 => "M5"
  | .M6 => "M6"
  | .M7 => "M7"
  | .M8 => "M8"
  | .M9 => "M9"
  | .M10 => "M10"
  | .M11 => "M11"
  | .M12 => "M12"
  | .N1 => "N1"
  | .U1 => "U1"
  | .U2 => "U2"
  | .U3 => "U3"
  | .U4 => "U4"
  | .U5 => "U5"
  | .U6 => "U6"
  | .U7 => "U7"
  | .U8 => "U8"
  | .U9 => "U9"
  | .C1 => "C1"
  | .C2 => "C2"
  | .C3 => "C3"
  | .C4 => "C4"
  | .C5 => "C5"
  | .C6 => "C6"
  | .C7 => "C7"
  | .C8 => "C8"
  | .C9 => "C9"
  | .B3 => "B3"
  | .B4 => "B4"
  | .B2 => "B2"
  | .F1 => "F1"
  | .F2 => "F2"
  | .F3 => "F3"
  | .F4 => "F4"
  | .F5 => "F5"
  | .F6 => "F6"
  | .F7 => "F7"
  | .F8 => "F8"
  | .F9 => "F9"
  | .F10 => "F10"
  | .F11 => "F11"
  | .F12 => "F12"
  | .M14 => "M14"
  | .M15 => "M15"
  | .M16 => "M16"
  | .L1 => "L1"
  | .L2 => "L2"
  | .L3 => "L3"
  | .L4 => "L4"
  | .X1 => "X1"
  | .X2 => "X2"
  | .X3 => "X3"
  | .X4 => "X4"
  | .X5 => "X5"
  | .X6 => "X6"
  | .W1 => "W1"
  | .W2 => "W2"
  | .W3 => "W3"
  | .W4 => "W4"
  | .W5 => "W5"
  | .U15 => "U15"
  | .U10 => "U10"
  | .U11 => "U11"
  | .U12 => "U12"
  | .U13 => "U13"
  | .U14 => "U14"
  | .L6 => "L6"
  | .L7 => "L7"
  | .L8 => "L8"
  | .L9 => "L9"
  | .L10 => "L10"
  | .L11 => "L11"
  | .I1 => "I1"
  | .I2 => "I2"
  | .I3 => "I3"
  | .I4 => "I4"
  | .I5 => "I5"
  | .I6 => "I6"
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
  found: `int`
  write: type Celsius: int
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
