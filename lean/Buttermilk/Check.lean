import Buttermilk.File
import Buttermilk.Error
import Buttermilk.Valid
import Buttermilk.Conversion
import Buttermilk.Copy

/-!
# Checking a file

Which declarations the language accepts (notebook: reference/types,
reference/values and reference/operations): T1–T11, V1–V6 and O1–O9. Errors come
declaration by declaration, in the order they are written. Within a type: what it is
stored as, then its name (T3), then whether it can be written (T9), then a repeated
name (T4). Within a value: its type and value, then its name (V1), then a repeated
name (V2). Within an `op` line: its type (O1), then its form (O2), then its
parameters (O5) and result. Then each operation declared twice (O3), then each
loop (O8).
-/

namespace Buttermilk

-- #region names
/-- The T3 error for a name, if it breaks the rule: at the name, naming what is
wrong. -/
def typeNameError? (name : String) (position : Position) : Option Error :=
  match name.toList with
  | [] => some {
      id := .T3
      message := "a type name must not be empty"
      position
      found := .text name
      fix := "a name starting with A–Z" }
  | first :: rest =>
    if !first.isUpper then some {
      id := .T3
      message := "a type name must start with an uppercase letter"
      position
      found := .within first name
      fix := "a name starting with A–Z" }
    else
      match rest.find? (fun c => !c.isAlphanum) with
      | some c => some {
          id := .T3
          message := s!"`{c}` is not an ASCII letter or digit"
          position
          found := .within c name
          fix := "a name with only ASCII letters and digits" }
      | none => none

/-- The error for a value, part or tag name (V1, T6, T7), if it breaks the rule:
`what` names it, such as "a value name". -/
def lowerNameError? (id : ErrorId) (what : String) (name : String) (position : Position) :
    Option Error :=
  match name.toList with
  | [] => some {
      id
      message := s!"{what} must not be empty"
      position
      found := .text name
      fix := "a name starting with a–z" }
  | first :: rest =>
    if !first.isLower then some {
      id
      message := s!"{what} must start with a lowercase letter"
      position
      found := .within first name
      fix := "a name starting with a–z" }
    else
      match rest.find? (fun c => !c.isAlphanum) with
      | some c => some {
          id
          message := s!"`{c}` is not an ASCII letter or digit"
          position
          found := .within c name
          fix := "a name with only ASCII letters and digits" }
      | none => none

/-- A repeated name (T4, T5, T8, V2): `seen` holds each name so far, with where it was
first written. -/
def repeatError (id : ErrorId) (what : String) (seen : List (String × Position)) (name : Name) :
    List Error :=
  match seen.find? (·.1 == name.text) with
  | some (_, first) => [{
      id
      message := s!"`{name.text}` is already declared at {first.line}:{first.column}"
      position := name.position
      found := .text name.text
      fix := s!"a different name, or remove this {what}" }]
  | none => []

/-- The names seen so far, with this one added unless it is already there. -/
def addSeen (seen : List (String × Position)) (name : Name) : List (String × Position) :=
  if seen.any (·.1 == name.text) then seen else seen ++ [(name.text, name.position)]

/-- Each item's own errors, then T-or-V error for a name an earlier item has: the
pattern of parts, choices and declarations alike. -/
def walk {α : Type} (key : α → Name) (own : α → List Error) (id : ErrorId) (what : String) :
    List (String × Position) → List α → List Error
  | _, [] => []
  | seen, a :: as =>
    own a ++ repeatError id what seen (key a) ++ walk key own id what (addSeen seen (key a)) as

/-- The names seen after a walk over these items. -/
def seenAfter {α : Type} (key : α → Name) (seen : List (String × Position)) (as : List α) :
    List (String × Position) :=
  as.foldl (fun s a => addSeen s (key a)) seen
-- #endregion names

-- #region types
/-- Whether a character is an ASCII digit. -/
def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

/-- Whether a word is a number literal: digits, after `-` for a negative one. -/
def isNumeral (text : String) : Bool :=
  match text.toList with
  | '-' :: digits => !digits.isEmpty && digits.all isDigit
  | digits => !digits.isEmpty && digits.all isDigit

/-- Whether a word names a primitive. -/
def isPrimitive (word : String) : Bool := (Primitive.ofName? word).isSome

/-- Whether a type of this name is declared in the file. -/
def isDeclared (file : File) (word : String) : Bool := (file.typeNamed? word).isSome

/-- A part's own errors: its name (T6), then its type, a primitive (T2) or not
declared (T10). -/
def partErrors (file : File) (part : PartDecl) : List Error :=
  (lowerNameError? .T6 "a part name" part.name.text part.name.position).toList ++
    (if isPrimitive part.type.text then [{
      id := .T2
      message := "a part's type must be a declared type, not a primitive"
      position := part.type.position
      found := .text part.type.text
      fix := "a declared type, such as `Meters` for `type Meters: int`" }]
    else if !isDeclared file part.type.text then [{
      id := .T10
      message := s!"`{part.type.text}` is not a declared type"
      position := part.type.position
      found := .text part.type.text
      fix := s!"declare it, `type {part.type.text}: int`, or use a declared type" }]
    else [])

/-- The errors in parts: each part's own, and a repeated part name (T5). -/
def partsErrors (file : File) (parts : List PartDecl) : List Error :=
  walk (·.name) (partErrors file) .T5 "part" [] parts

/-- A choice's own errors: its tag (T7), then its parts. -/
def choiceErrors (file : File) (choice : ChoiceDecl) : List Error :=
  (lowerNameError? .T7 "a tag" choice.tag.text choice.tag.position).toList ++
    partsErrors file choice.parts

/-- The errors in what a type is stored as: a primitive (T1), parts, or at least two
choices (T11) with no repeated tag (T8). -/
def bodyErrors (file : File) (t : TypeDecl) : List Error :=
  match t.body with
  | .stored representation =>
    if isPrimitive representation.text then [] else [{
      id := .T1
      message := "a type must be stored as a primitive"
      position := representation.position
      found := .text representation.text
      fix := "int" }]
  | .parts parts => partsErrors file parts
  | .choices choices =>
    (if choices.length < 2 then [{
      id := .T11
      message := "a type with choices must have at least two"
      position := t.name.position
      found := .text t.name.text
      fix := "add a second choice, such as `on | off`" }] else []) ++
      walk (·.tag) (choiceErrors file) .T8 "choice" [] choices
  | .range item =>
    if rangeItemOK file item.text then [] else [{
      id := .R1, position := item.position, found := .text item.text,
      message := "a range needs a declared integer endpoint type",
      fix := "a type stored as int or long" }]
  | .list item _ =>
    if isPrimitive item.text then [{
      id := .L1
      message := "a list's items are of a declared type, not a primitive"
      position := item.position
      found := .text item.text
      fix := s!"a declared type, such as `Name` for `type Name: {item.text}`" }]
    else if !isDeclared file item.text then [{
      id := .L1
      message := s!"`{item.text}` is not a declared type"
      position := item.position
      found := .text item.text
      fix := s!"declare it, `type {item.text}: string`, or use a declared type" }]
    else []
-- #endregion types

-- #region writable
/-- Adding names not yet known, from a list of names, leaves fewer of them unknown. -/
theorem unknown_shrinks {α : Type} [DecidableEq α] (names known added : List α)
    (hsub : ∀ x ∈ added, x ∈ names ∧ known.contains x = false) (hne : added ≠ []) :
    (names.filter (fun n => !(known ++ added).contains n)).length <
      (names.filter (fun n => !known.contains n)).length := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil added hne
  have hsplit : names.filter (fun n => !(known ++ added).contains n) =
      (names.filter (fun n => !known.contains n)).filter (fun n => !(known ++ added).contains n) := by
    rw [List.filter_filter]
    congr 1
    funext n
    simp only [List.contains_append, Bool.not_or]
    cases known.contains n <;> simp
  rw [hsplit, List.length_filter_lt_length_iff_exists]
  refine ⟨x, ?_, ?_⟩
  · have h2 := (hsub x hx).2
    simp only [List.mem_filter]
    exact ⟨(hsub x hx).1, by simpa using h2⟩
  · simpa [List.contains_append] using fun _ => hx

/-- Whether the type of this name has a value that can be written, given the types in
`known` that have one. -/
def canWrite (file : File) (known : List String) (name : String) : Bool :=
  match file.typeNamed? name with
  | none => false
  | some t =>
    match t.body with
    | .stored _ | .range _ => true
    | .parts parts => parts.all (fun part => known.contains part.type.text)
    | .choices choices =>
      choices.any (fun choice => choice.parts.all (fun part => known.contains part.type.text))
    | .list item nonEmpty => !nonEmpty || known.contains item.text

/-- The names of the file's types that have a value that can be written: from those
in `known`, add every type that can be written given them, until none is added. -/
def writableFrom (file : File) (known : List String) : List String :=
  let added := (file.allTypes.map (·.name.text)).filter
    (fun name => !known.contains name && canWrite file known name)
  if added = [] then known else writableFrom file (known ++ added)
termination_by (file.allTypes.map (·.name.text)).filter (fun name => !known.contains name) |>.length
decreasing_by
  apply unknown_shrinks _ _ _ _ (by assumption)
  intro x hx
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hx
  exact ⟨hx.1, hx.2.1⟩

/-- The names of the file's types that have a value that can be written (T9). -/
def writable (file : File) : List String := writableFrom file []
-- #endregion writable

-- #region values
/-- Whether the type declares this operation (O4). -/
def declares (file : File) (type : String) (op : Op) : Bool :=
  file.ops.any fun d => d.type.text == type && d.symbols.any (·.op == op)

/-- A name and the parts it follows, as written: `p.x`. -/
def pathText (head : Name) (parts : List Name) : String :=
  parts.foldl (fun text part => text ++ "." ++ part.text) head.text

/-- The errors in following parts from a type, to a value that must have the type
`expected` (O7, O9). `head` and `parts` are the whole path, for the message. -/
def followErrors (file : File) (head : Name) (whole : List Name) (expected : String) :
    String → List Name → List Error
  | type, [] =>
    if type == expected then [] else [{
      id := .O9
      message := s!"`{pathText head whole}` has type `{type}`, but `{expected}` is expected here"
      position := head.position
      found := .text (pathText head whole)
      fix := s!"a value of type `{expected}`" }]
  | type, part :: parts =>
    match file.typeNamed? type with
    | some { body := .parts ps, .. } =>
      match ps.find? (·.name.text == part.text) with
      | some p => followErrors file head whole expected p.type.text parts
      | none => [{
          id := .O7
          message := s!"`{type}` has no part `{part.text}`"
          position := part.position
          found := .text part.text
          fix := s!"one of the parts of `{type}`: {", ".intercalate (ps.map (·.name.text))}" }]
    | some { body := .range item, .. } =>
      if part.text == "start" || part.text == "end" then followErrors file head whole expected item.text parts
      else [{
        id := .O7, position := part.position, found := .text part.text,
        message := s!"`{type}` has no part `{part.text}`", fix := "start or end" }]
    | some (t@{ body := .list item _, .. }) =>
      if part.text == "first" then
        if file.declaredOps.contains (type, .first) then followErrors file head whole expected item.text parts
        else [{
          id := .O4
          message := s!"`{type}` does not declare `first`"
          position := part.position
          found := .text part.text
          fix := s!"add `op {type}: first`" }]
      else match file.countPartResult? t part.text with
      | some countType => followErrors file head whole expected countType parts
      | none => [{
        id := .O7
        message := s!"`{type}` is a list, so it has no part `{part.text}`"
        position := part.position
        found := .text part.text
        fix := if part.text == "count" then "import `count` from `std.lists` and use `count<Result>(items)`"
          else "`first`, granted on its `op` line for a nonempty list" }]
    | _ => [{
        id := .O7
        message := s!"`{type}` has no parts, so it has no part `{part.text}`"
        position := part.position
        found := .text part.text
        fix := s!"`{pathText head (whole.take (whole.length - parts.length - 1))}` alone" }]

/-- The active arm determines the first part of a matched name's path. -/
def followScopedErrors (file : File) (scope : ValueScope) (head : Name) (parts : List Name)
    (expected type : String) : List Error :=
  match parts, scope.choices.lookup head.text with
  | part :: rest, some choice =>
    match choice.parts.find? (·.name.text == part.text) with
    | some field => followErrors file head parts expected field.type.text rest
    | none => [{
      id := .O7
      message := s!"the `{choice.tag.text}` choice of `{type}` has no part `{part.text}`"
      position := part.position
      found := .text part.text
      fix := "read a part in an arm for a choice that declares it" }]
  | _, _ => followErrors file head parts expected type parts

/-- B2: a platform type that comes in is made by the platform, so a value of it is
made only where a test plays the platform's part. -/
def madeInErrors (file : File) (test : Bool) (name : String) (position : Position) (found : String) :
    List Error :=
  if !test && file.platformDir? name == some .in then [{
    id := .B2
    message := s!"`{name}` comes from the framework, so Buttermilk can't make one"
    position
    found := .text found
    fix := s!"make it in a `test`, or receive it as an entry point's parameter: `entry fn handle({name.decapitalize}: {name})`" }]
  else []

theorem madeInErrors_eq_nil_iff (file : File) (test : Bool) (name : String) (position : Position)
    (found : String) :
    madeInErrors file test name position found = [] ↔ (test = false → file.platformDir? name ≠ some .in) := by
  unfold madeInErrors
  cases test <;> by_cases h : file.platformDir? name = some .in <;> simp [h]

/-- Check the subject and tags before checking the arm bodies. -/
def matchFormError? (file : File) (env : List (String × String)) (subject : Name)
    (arms : List (MatchArm Value)) (position : Position) : Option Error :=
  let subjectError := fun message => some {
    id := .MA1, message, position := subject.position, found := .text subject.text,
    fix := "a name whose type has choices" }
  match nameType file env subject.text with
  | none => subjectError s!"`{subject.text}` is not a declared value"
  | some type =>
    match file.typeNamed? type with
    | some { body := .choices choices, .. } =>
      let tags := arms.map (·.tag)
      if Match.Exhaustive choices tags then none
      else
        let unknown := tags.find? (fun armTag => (Match.choiceFor choices armTag.text).isNone)
        match unknown with
        | some armTag => some {
          id := .MA2, message := s!"`{armTag.text}` is not a choice of `{type}`",
          position := armTag.position, found := .text armTag.text,
          fix := "use a tag declared by the matched type" }
        | none =>
          let repeats := walk id (fun _ => []) .MA2 "arm" [] tags
          match repeats with
          | error :: _ => some error
          | [] =>
            let missing := choices.filter (fun choice => !tags.any (·.text == choice.tag.text))
            let names := ", ".intercalate (missing.map (fun choice => s!"`{choice.tag.text}`"))
            some {
              id := .MA2, message := s!"missing match arms for {names}", position, found := .text "match",
              fix := "add one arm for each missing tag" }
    | _ => subjectError s!"`{type}` has no choices to match"

/-- The shape checker accepts exactly a named sum value with exhaustive arms. -/
theorem matchFormError?_eq_none_iff (file : File) (env : List (String × String))
    (subject : Name) (arms : List (MatchArm Value)) (position : Position) :
    matchFormError? file env subject arms position = none ↔
      ∃ type decl choices, nameType file env subject.text = some type ∧
        file.typeNamed? type = some decl ∧ decl.body = .choices choices ∧
        Match.Exhaustive choices (arms.map (·.tag)) := by
  cases ht : nameType file env subject.text with
  | none => simp [matchFormError?, ht]
  | some type =>
    cases hd : file.typeNamed? type with
    | none => simp [matchFormError?, ht, hd]
    | some decl =>
      obtain ⟨name, body⟩ := decl
      cases body with
      | choices choices =>
        by_cases exhaustive : Match.Exhaustive choices (arms.map (·.tag))
        · simp [matchFormError?, ht, hd, exhaustive]
        · simp [matchFormError?, ht, hd, exhaustive]
          split
          · simp
          · split <;> simp
      | _ => simp [matchFormError?, ht, hd]

private def matchUnavailable (position : Position) : Error :=
  { id := .MA0, message := "match expressions are only supported in function bodies", position,
    found := .text "match", fix := "put the match in a function body" }

local instance : Coe (List (String × String)) ValueScope where
  coe values := { values }

/-- Following parts from a type, to any type (O7). -/
def followAnyErrors (file : File) (head : Name) (whole : List Name) :
    String → List Name → List Error
  | _, [] => []
  | type, part :: parts =>
    match file.typeNamed? type with
    | some { body := .parts ps, .. } =>
      match ps.find? (·.name.text == part.text) with
      | some p => followAnyErrors file head whole p.type.text parts
      | none => [{
          id := .O7
          message := s!"`{type}` has no part `{part.text}`"
          position := part.position
          found := .text part.text
          fix := s!"one of the parts of `{type}`: {", ".intercalate (ps.map (·.name.text))}" }]
    | some { body := .range item, .. } =>
      if part.text == "start" || part.text == "end" then followAnyErrors file head whole item.text parts
      else [{
        id := .O7, position := part.position, found := .text part.text,
        message := s!"`{type}` has no part `{part.text}`", fix := "start or end" }]
    | some (t@{ body := .list item _, .. }) =>
      if part.text == "first" then
        if file.declaredOps.contains (type, .first) then followAnyErrors file head whole item.text parts
        else [{
          id := .O4
          message := s!"`{type}` does not declare `first`"
          position := part.position
          found := .text part.text
          fix := s!"add `op {type}: first`" }]
      else match file.countPartResult? t part.text with
      | some countType => followAnyErrors file head whole countType parts
      | none => [{
        id := .O7
        message := s!"`{type}` is a list, so it has no part `{part.text}`"
        position := part.position
        found := .text part.text
        fix := if part.text == "count" then "import `count` from `std.lists` and use `count<Result>(items)`"
          else "`first`, granted on its `op` line for a nonempty list" }]
    | _ => [{
        id := .O7
        message := s!"`{type}` has no parts, so it has no part `{part.text}`"
        position := part.position
        found := .text part.text
        fix := s!"`{pathText head (whole.take (whole.length - parts.length - 1))}` alone" }]

/-- Why a match on parts stands where it was written: `File.resolve` binds the parts
where they lead to a value with choices and a function can run the match (MA1). -/
def matchPartError (file : File) (env : ValueScope) (head : Name) (parts : List Name) : Error :=
  let subjectError := fun message fix => {
    id := .MA1, message, position := head.position, found := .text (pathText head parts), fix : Error }
  match nameType file env.values head.text with
  | none => subjectError s!"`{head.text}` is not a declared value" "a name whose type has choices"
  | some type =>
    match env.follow file head parts with
    | none =>
      let missing := if (env.choices.lookup head.text).isSome then followScopedErrors file env head parts type type
        else followAnyErrors file head parts type parts
      missing.headD (subjectError s!"`{pathText head parts}` is not a value" "a part whose type has choices")
    | some type =>
      match file.typeNamed? type with
      | some { body := .choices _, .. } =>
        subjectError "matches on a part are only supported in function bodies" "put the match in a function body"
      | _ => subjectError s!"`{type}` has no choices to match" "a part whose type has choices"

/-- The errors in a value given to a parameter of this type (M9, O6, O7). -/
def argErrors (file : File) (env : ValueScope) (type : String) : Value → List Error
  | .path head parts =>
    match nameType file env.values head.text with
    | some t =>
      match env.follow file head parts with
      | some t' =>
        if type == "any" || t' == type then [] else [{
          id := .M9
          message := s!"`{pathText head parts}` has type `{t'}`, but the parameter takes `{type}`"
          position := head.position
          found := .text (pathText head parts)
          fix := s!"a value of `{type}`" }]
      | none =>
        if (env.choices.lookup head.text).isSome then followScopedErrors file env head parts t t
        else followAnyErrors file head parts t parts
    | none => [{
        id := .O6
        message := s!"`{head.text}` is not a declared value"
        position := head.position
        found := .text head.text
        fix := s!"declare it first, `let {head.text}: Type = …`, or use a declared value" }]
  | v => [{
      id := .M9
      message := "a call takes names, or parts of them"
      position := v.position
      found := .text (match v with | .number digits _ => digits | .text .. => "\"" | .list .. => "[" | _ => "(")
      fix := "name the value first, `let name: Type = …`, then pass `name`" }]

/-- The errors in a call's values (M9): one for each parameter, each fitting it. -/
def argsErrors (file : File) (env : ValueScope) (contract operation : Name)
    (params : List ParamDecl) (arguments : List Value) : List Error :=
  if params.length == arguments.length then
    (params.zip arguments).flatMap fun pa => argErrors file env pa.1.type.text pa.2
  else [{
    id := .M9
    message := s!"`{contract.text}.{operation.text}` takes {params.length} values, not {arguments.length}"
    position := operation.position
    found := .text operation.text
    fix := s!"{contract.text}.{operation.text}({", ".intercalate (params.map (·.name.text))})" }]

/-- The errors in a call's operation and values (M8, M9), when its contract is
declared. -/
def callErrors (file : File) (env : ValueScope) (contract operation : Name)
    (arguments : List Value) : List Error :=
  match file.contractNamed? contract.text with
  | some c =>
    match c.opNamed? operation.text with
    | some o => argsErrors file env contract operation o.params arguments
    | none => [{
        id := .M8
        message := s!"`{contract.text}` has no operation `{operation.text}`"
        position := operation.position
        found := .text operation.text
        fix := s!"one of the operations of `{contract.text}`: {", ".intercalate (c.ops.map (·.name.text))}" }]
  | none => []

/-- A name declared twice among the values so far (M11). -/
def dupErrors (env : List (String × String)) (name : Name) : List Error :=
  if (env.map (·.1)).contains name.text then [{
    id := .M11
    message := s!"`{name.text}` is already declared in `main`"
    position := name.position
    found := .text name.text
    fix := "a different name" }] else []

/-- A value's type is a declared type: not a primitive (T2), and declared (V4). -/
def letTypeErrors (file : File) (type : Name) : List Error :=
  if isPrimitive type.text then [{
    id := .T2
    message := "a value's type must be a declared type, not a primitive"
    position := type.position
    found := .text type.text
    fix := "a declared type, such as `Celsius` for `type Celsius: int`" }]
  else if !isDeclared file type.text then [{
    id := .V4
    message := s!"`{type.text}` is not a declared type"
    position := type.position
    found := .text type.text
    fix := s!"declare it, `type {type.text}: int`, or use a declared type" }]
  else []

/-- A call's platform is one with operations (M4), and the function needs it (M6). -/
def needCallErrors (file : File) (needs : List String) (contract operation : Name) : List Error :=
  if !(file.contractNamed? contract.text).isSome then [{
    id := .M4
    message := s!"`{contract.text}` is not a platform with operations to call"
    position := contract.position
    found := .text contract.text
    fix := s!"declare it, `platform {contract.text} \{ fn {operation.text}(value: any): unit }`" }]
  else if !needs.contains contract.text then [{
    id := .M6
    message := s!"this function calls `{contract.text}` without declaring it in `needs`"
    position := contract.position
    found := .text contract.text
    fix := s!"add it: `needs \{ {contract.text} }`" }]
  else []

/-- A call's answer is named for a value of the function's own (V1, M11), or `_`. -/
def askNameErrors (env : List (String × String)) (name : Name) : List Error :=
  if name.text == "_" then []
  else (lowerNameError? .V1 "a value name" name.text name.position).toList ++ dupErrors env name

/-- A call whose answer nothing takes returns nothing (M16). -/
def dropErrors (file : File) (contract operation : Name) : List Error :=
  match file.contractNamed? contract.text with
  | some c =>
    match c.opNamed? operation.text with
    | some o =>
      if o.result.text == "unit" then [] else [{
        id := .M16
        message := s!"`{contract.text}.{operation.text}` returns `{o.result.text}`, which nothing takes"
        position := contract.position
        found := .text contract.text
        fix := s!"take it, `let name: {o.result.text} = {contract.text}.{operation.text}(…)`, or drop it, " ++
          s!"`let _: {o.result.text} = {contract.text}.{operation.text}(…)`" }]
    | none => []
  | none => []

/-- What a call answers is a value of the `let`'s type (O9). -/
def askErrors (file : File) (contract operation type : Name) : List Error :=
  match file.contractNamed? contract.text with
  | some c =>
    match c.opNamed? operation.text with
    | some o =>
      if o.result.text == type.text then [] else [{
        id := .O9
        message := s!"`{contract.text}.{operation.text}` returns `{o.result.text}`, but `{type.text}` is expected here"
        position := operation.position
        found := .text operation.text
        fix := s!"let {"{"}name{"}"}: {o.result.text} = {contract.text}.{operation.text}(…)" }]
    | none => []
  | none => []

/-- An error for a declaration that nothing uses (U1–U7). -/
def unusedError (id : ErrorId) (message : String) (name : Name)
    (fix : String := "use it, or remove it") : Error :=
  { id, message, position := name.position, found := .text name.text, fix }

private def armLocalErrors (file : File) (scope : ValueScope) (name : Name) (steps : List Step)
    (result : Value) (resultType : String) : List Error :=
  if name.text == "_" then []
  else
    let (uses, out) := stepsUses file scope steps
    let use := Use.inScope name.text
    if uses.contains use || (result.uses file out resultType).contains use then []
    else [unusedError .U6 s!"`{name.text}` is never used" name]

/-- Why a value with choices is not compared this way: by order, or with no choice on
either side that is written alone and has no parts. -/
private def choiceComparisonErrors (file : File) (env : List (String × String)) (op : OpSym) (type : String) (left right : Value) : List Error :=
  let refuse := fun message fix => [{ id := .IF1, message, position := op.position, found := .text op.op.symbol, fix : Error }]
  let withParts := [left, right].findSome? fun
    | .tag tag _ => some tag
    | .path tag [] => (choiceOf? file type tag.text).bind fun c => if c.parts.isEmpty then none else some tag
    | _ => none
  let plain := [left, right].any fun v => (comparedChoice? file type v).isSome
  -- A lone name that is neither a choice nor a value is reported as itself (V5).
  let undeclared := [left, right].any fun
    | .path name [] => (choiceOf? file type name.text).isNone && (nameType file env name.text).isNone
    | _ => false
  if !op.op.isEquality then refuse s!"`{type}` has choices, so it has no order" "`==` or `!=`, with one of its choices"
  else match withParts with
    | some tag => refuse s!"`{tag.text}` has parts, so `{op.op.symbol}` can't compare it" s!"match … \{ {tag.text} => … }"
    | none =>
      if !file.declaredOps.contains (type, op.op) then [{
        id := .O4, message := s!"`{type}` does not declare `{op.op.symbol}`",
        position := op.position, found := .text op.op.symbol,
        fix := s!"declare it with `op {type}: {op.op.symbol}`" }]
      else if plain || undeclared then []
      else refuse s!"a value of `{type}` is compared only with one of its choices, written by name"
        "write the choice on one side, or match the value"

/-- The named type of a comparison, and its opted-in operator. -/
private def comparisonErrors (file : File) (env : List (String × String)) (op : OpSym) (type : String) (left right : Value) : List Error :=
  let representations := if op.op.isOrdering then "`int`- or `long`" else "`int`-, `long`- or `string`"
  let badType : List Error := [{
    id := .IF1, message := s!"this comparison requires a declared {representations}-backed type",
    position := op.position, found := .text op.op.symbol,
    fix := s!"compare values of the same declared {representations}-backed type" }]
  match file.typeNamed? type with
  | some { body := .stored repr, .. } =>
    if (repr.text == "int" || repr.text == "long" || (op.op.isEquality && repr.text == "string")) && op.op.isComparison then
      if file.declaredOps.contains (type, op.op) then [] else [{
        id := .O4, message := s!"`{type}` does not declare `{op.op.symbol}`",
        position := op.position, found := .text op.op.symbol,
        fix := s!"declare it with `op {type}: {op.op.symbol}`" }]
    else badType
  | some { body := .choices _, .. } => choiceComparisonErrors file env op type left right
  | some { body := .list .., .. } =>
    if !isListEmptyTest op.op left right then [{
      id := .IF1, message := "a list can only be compared with the empty list",
      position := op.position, found := .text op.op.symbol, fix := "write a list path followed by `== []`" }]
    else if file.declaredOps.contains (type, .equal) then []
    else [{
      id := .O4, message := s!"`{type}` does not declare `==`",
      position := op.position, found := .text op.op.symbol, fix := s!"declare it with `op {type}: ==`" }]
  | _ => badType

/-- Closed integer arithmetic is enough to diagnose a statically zero divisor. -/
private def divisionConstant (wide : Bool) : Value → Option Int
  | .number text _ => text.toInt?
  | .binary op left right => do
    let a ← divisionConstant wide left
    let b ← divisionConstant wide right
    if op.op.canEvaluate b then some (op.op.arithmetic wide a b) else none
  | _ => none

private def divisionErrors (file : File) (type : String) (op : OpSym) (right : Value) : List Error :=
  if literalDivisionOK op.op right then []
  else if divisionConstant (file.isLong type) right == some 0 then [{
    id := .O11, position := op.position, found := .text "/",
    message := "division by zero", fix := "use a nonzero divisor" }]
  else [{
    id := .O10, position := op.position, found := .text "/",
    message := "division with a nonliteral divisor belongs in a function body",
    fix := "divide inside a function or use a nonzero literal divisor" }]

private theorem divisionErrors_eq_nil (file : File) (type : String) (op : OpSym) (right : Value) :
    divisionErrors file type op right = [] ↔ literalDivisionOK op.op right = true := by
  unfold divisionErrors
  split <;> simp_all
  split <;> simp

mutual
/-- The removal fold's empty-case flag uses the same internal numbers as joined conditions. -/
private def internalFoldSeed (type : String) : Value → Bool
  | .number "0" _ => type == joinedType
  | _ => false

/-- The errors in a value given the type of this name and the parameters in scope
(V3, V5, O4, O6, O7, O9). -/
def fitErrors (file : File) (test : Bool) (env : ValueScope) (needs : List String) : Value → String → List Error
  | .number text position, name =>
    madeInErrors file test name position text ++
    let doesNotFit (representation : String) : List Error := [{
      id := .V5
      message := s!"`{text}` does not fit `{name}`"
      position
      found := .text text
      fix := s!"a number `{name}` can hold, from {integerMin representation} to {integerMax representation}" }]
    match file.typeNamed? name with
    | some t@{ body := .stored representation, .. } =>
      if (representation.text == "int" || representation.text == "long") && isNumeral text &&
          decide (integerMin representation.text ≤ text.toInt!) &&
          decide (text.toInt! ≤ integerMax representation.text) then
        if t.admits text.toInt! then [] else [{
          id := .V5
          message := s!"`{text}` is outside `{name}`'s range"
          position
          found := .text text
          fix := s!"a number in {(t.limits.map fun (lo, hi) => s!"{lo.text}..<{hi.text}").getD ""}" }]
      else doesNotFit representation.text
    | _ => doesNotFit "int"
  | .decimal digits position, name =>
    madeInErrors file test name position digits ++
    match file.typeNamed? name with
    | some { body := .stored representation, .. } =>
      if representation.text == "double" then [] else [{
        id := .V5
        message := s!"decimal does not fit `{name}`, which is stored as `{representation.text}`"
        position
        found := .text digits
        fix := s!"a value `{name}` can hold" }]
    | _ => [{
        id := .V5
        message := s!"decimal does not fit `{name}`"
        position
        found := .text digits
        fix := s!"a value `{name}` can hold" }]
  | .text _ position, name =>
    madeInErrors file test name position "\"" ++
    match file.typeNamed? name with
    | some { body := .stored representation, .. } =>
      if representation.text == "string" then [] else [{
        id := .V5
        message := s!"text does not fit `{name}`, which is stored as `{representation.text}`"
        position
        found := .text "\""
        fix := s!"a value `{name}` can hold" }]
    | _ => [{
        id := .V5
        message := s!"text does not fit `{name}`"
        position
        found := .text "\""
        fix := s!"a value `{name}` can hold" }]
  | .parts fields position, name =>
    madeInErrors file test name position "(" ++
    match file.typeNamed? name with
    | some { body := .parts parts, .. } => fieldsErrors file test env needs fields parts position
    | _ => [{
        id := .V5
        message := s!"`{name}` is not written with parts"
        position
        found := .text "("
        fix := s!"a value `{name}` can hold" }]
  | .tag tag fields, name =>
    madeInErrors file test name tag.position tag.text ++
    match file.typeNamed? name with
    | some { body := .choices choices, .. } =>
      match choices.find? (·.tag.text == tag.text) with
      | some choice => fieldsErrors file test env needs fields choice.parts tag.position
      | none => [{
          id := .V5
          message := s!"`{tag.text}` is not a choice of `{name}`"
          position := tag.position
          found := .text tag.text
          fix := s!"one of the choices of `{name}`" }]
    | _ => [{
        id := .V5
        message := s!"`{name}` has no choices, so `{tag.text}` is not one of them"
        position := tag.position
        found := .text tag.text
        fix := s!"a value `{name}` can hold" }]
  | .path head parts, name =>
    let named : List Error :=
      match nameType file env.values head.text with
      | some type => followScopedErrors file env head parts name type
      | none =>
        match file.typeNamed? name with
        | some { body := .choices _, .. } =>
          if parts.isEmpty then [{
            id := .V5
            message := s!"`{head.text}` is not a choice of `{name}`, or a declared value"
            position := head.position
            found := .text head.text
            fix := s!"one of the choices of `{name}`" }]
          else [{
            id := .O6
            message := s!"`{head.text}` is not a declared value"
            position := head.position
            found := .text head.text
            fix := s!"declare it, `let {head.text}: {name} = …`, or use a declared value" }]
        | _ => [{
            id := .O6
            message := s!"`{head.text}` is not a declared value"
            position := head.position
            found := .text head.text
            fix := s!"declare it, `let {head.text}: {name} = …`, or use a declared value" }]
    if parts.isEmpty then
      match choiceOf? file name head.text with
      | some choice =>
        madeInErrors file test name head.position head.text ++
        match choice.parts with
        | [] => []
        | part :: _ => [{
            id := .V3
            message := s!"the part `{part.name.text}` is missing"
            position := head.position
            found := .text head.text
            fix := s!"`{head.text}({part.name.text} = …)`, every part in order" }]
      | none => named
    else named
  | .binary op left right, name =>
    (if declares file name op.op && !(op.op.onList || op.op.isComparison) then [] else [{
      id := .O4
      message := s!"`{name}` does not declare `{op.op.symbol}`"
      position := op.position
      found := .text op.op.symbol
      fix := s!"add `op {name}: {op.op.symbol}`" }]) ++
      fitErrors file test env needs left name ++ fitErrors file test env needs right name ++
      divisionErrors file name op right

  | .call fn arguments, name =>
    match file.fnNamed? fn.text with
    | none =>
      let mapRemoval := fn.text == mapRemovalMarker
      let removal := blockedRemovalOperation? fn.text
      let countError := countErrorMessage? fn.text
      [{
        id := if countError.isSome then .L6 else .F5
        message := if mapRemoval then
          "removeItem requires a successful lookup of the same map and key"
        else countError.getD (removal.map (fun op =>
          if op == removeSetItemName then
            "removeItem needs a nonempty set receiver, a compatible remainder set, and outcome arms"
          else if op == getMapItemName then
            "getItem needs a map receiver, a key, and outcome arms"
          else if op == replaceMapItemName then
            "replaceItem requires a successful lookup of the same map and key"
          else if op == addItemName then
            "addItem needs an unbounded set receiver and an item, or a map receiver, a key, and a value"
          else s!"`{op}` needs outcome arms on the receiver of a list's function")
          |>.getD s!"`{fn.text}` is not a declared function")
        position := fn.position
        found := .text (if mapRemoval then removeMapItemName
          else if countError.isSome then countName else removal.getD fn.text)
        fix := if mapRemoval then
          "import removeItem from std.maps and use it on the receiver and key in matched(value)"
        else if countError.isSome then
          "import `count`, give it a list of known length and choose a declared integer type that holds the answer"
        else if removal == some getMapItemName then
          "use the receiver and a key with `noMatch` and `matched(value)` arms"
        else if removal == some replaceMapItemName then
          "import replaceItem from std.maps and use it on the receiver and key in matched(value)"
        else if removal == some addItemName then
          "use the receiver and arguments with `alreadyPresent` and `inserted(updated)` arms"
        else if removal.isSome then
          "use the receiver and its item predicate, with `noMatch` and `matched(remaining)` arms"
        else s!"declare it, `fn {fn.text}(…): {name} \{ … }`, or call a declared function" }]
    | some f =>
      if f.entry then [{
        id := .F5
        message := s!"`{fn.text}` is an entry point: only what is outside Buttermilk calls it"
        position := fn.position
        found := .text fn.text
        fix := "only a `test` calls an entry point: call a function that is no entry point" }]
      else if f.result.text != name then [{
        id := .O9
        message := s!"`{fn.text}` returns `{f.result.text}`, but `{name}` is expected here"
        position := fn.position
        found := .text fn.text
        fix := s!"a call that returns `{name}`, or another value of that type" }]
      else callArgsErrors file test env needs fn arguments f.params

  | .listAppend target item methodName receiver, name =>
    if receiver != name then [{
      id := .O9, position := methodName.position, found := .text methodName.text,
      message := s!"`{methodName.text}` returns `{receiver}`, but `{name}` is expected here",
      fix := s!"use the original list type `{receiver}`" }]
    else
      match file.listItem? receiver with
      | none => [{
        id := .O2, position := methodName.position, found := .text methodName.text,
        message := "append needs a named list", fix := "pass a named list as the first argument" }]
      | some itemType =>
        (if file.unboundedLength receiver then []
         else if env.hasAppendRoom file receiver target then [{
           id := .L9, position := methodName.position, found := .text methodName.text,
           message := "a guarded append belongs in a function body",
           fix := "guard the append in the body of a function" }]
         else [{
           id := .L8, position := methodName.position, found := .text methodName.text,
           message := s!"append cannot establish room in the bounded list `{receiver}`",
           fix := "compare the count of this list with its capacity before appending" }]) ++
        madeInErrors file test name methodName.position methodName.text ++
          fitErrors file test env needs target receiver ++ fitErrors file test env needs item itemType
  | .method target fn arguments receiver, name =>
    let uncalled : Error := {
      id := .F12
      message := s!"`{fn.text}` is called on a value whose type is not known"
      position := target.position
      found := .text fn.text
      fix := "call it on a name, a part of one, or a call: `price.doubled()`" }
    -- A copy that stands as written is one `File.resolve` could not write out (V6).
    let unknown : List Error := [match fn.text == copyName, target, arguments with
      | true, .path head path, [.parts fields _] => (copyError? file env name head path fields).getD uncalled
      | _, _, _ => uncalled]
    let noSuch : List Error := [{
      id := .F11
      message := s!"`{receiver}` has no function `{fn.text}`"
      position := fn.position
      found := .text fn.text
      fix := s!"declare it, `fn (value: {receiver}) {fn.text}(…): {name} \{ … }`, or call one `{receiver}` has" }]
    match env.typeOf? file target with
    | none => unknown
    | some t =>
      if t != receiver then unknown
      else match file.fnNamed? (methodKey receiver fn.text) with
        | none => noSuch
        | some f =>
          if !f.method || f.entry then noSuch
          else if f.result.text != name then [{
            id := .O9
            message := s!"`{fn.text}` returns `{f.result.text}`, but `{name}` is expected here"
            position := fn.position
            found := .text fn.text
            fix := s!"a call that returns `{name}`, or another value of that type" }]
          else match f.params with
            | [] => noSuch
            | recv :: params =>
              if recv.type.text != receiver then noSuch
              else fitErrors file test env needs target receiver ++ callArgsErrors file test env needs fn arguments params

  | .forValue item collection collectionType accumulator initial body position, type =>
    let unavailable : Error := {
      id := .FO0, message := "for expressions are supported in function bodies",
      position := position, found := .text "for", fix := "move the loop inside a function" }
    let invalid : Error := {
      id := .FO1, message := "the loop needs a named list or range",
      position := collection.position, found := .text "for", fix := "iterate over a value of list or range type" }
    let duplicate : Error := {
      id := .FO2, message := "the item and accumulator need different names",
      position := accumulator.position, found := .text accumulator.text, fix := "choose a different accumulator name" }
    (lowerNameError? .V1 "an item name" item.text item.position).toList ++
    (lowerNameError? .V1 "an accumulator name" accumulator.text accumulator.position).toList ++
    dupErrors env.values item ++ dupErrors env.values accumulator ++
    (match file.iterationItem? collectionType with
    | some itemType =>
      fitErrors file test env needs collection collectionType ++
        (if internalFoldSeed type initial then []
         else fitErrors file test env needs initial type) ++
        let witnessed := if (file.listItem? collectionType).isSome then env.observeListItem collection else env
        conditionalBranchErrors file test ((witnessed.bind item.text itemType).bind accumulator.text type) needs body type
    | none => [invalid]) ++ (if item.text == accumulator.text then [duplicate] else []) ++ [unavailable]
  | .ifValue op left right operandType yes no position, type =>
    -- A joined condition compares the number the reader wrote for it, which needs no `op`.
    if operandType == joinedType then
      fitErrors file test env needs left joinedType ++
        conditionalBranchErrors file test env needs yes type ++
        conditionalBranchErrors file test env needs no type ++
        [{ id := .IF0, message := "if expressions are only supported in function bodies", position,
           found := .text "if", fix := "move the conditional into a function body" }]
    else
    let predicateErrors := comparisonErrors file env.values op operandType left right
    let testsEmpty := (file.listItem? operandType).isSome && isListEmptyTest op.op left right
    let otherwise := env.assumeListLength op.op left right false
    let otherwise := if testsEmpty then otherwise.observeListItem left else otherwise
    (if predicateErrors.isEmpty then
      -- A compared choice is only looked for, so the platform can be the one that makes it.
      (if (comparedChoice? file operandType left).isSome then [] else fitErrors file test env needs left operandType) ++
        (if testsEmpty || (comparedChoice? file operandType right).isSome then [] else fitErrors file test env needs right operandType)
     else predicateErrors) ++
    conditionalBranchErrors file test (env.assumeListLength op.op left right true) needs yes type ++
    conditionalBranchErrors file test otherwise needs no type ++
    [{ id := .IF0, message := "if expressions are only supported in function bodies", position,
       found := .text "if", fix := "move the conditional into a function body" }]
  | .matchCall fn _ _ position, _ =>
    match file.fnNamed? fn.text with
    | none => [{
      id := .F5, message := s!"`{fn.text}` is not a declared function", position := fn.position,
      found := .text fn.text, fix := "call a declared function that returns a choice" }]
    | some called =>
      match file.typeNamed? called.result.text with
      | some { body := .choices _, .. } => [matchUnavailable position]
      | _ => [{
          id := .MA1, message := s!"`{fn.text}` returns `{called.result.text}`, which has no choices to match",
          position := fn.position, found := .text fn.text, fix := "call a function whose result type has choices" }]
  | .matchValue subject (part :: parts) _ _, _ => [matchPartError file env subject (part :: parts)]
  | .matchValue subject [] arms position, type =>
    match matchFormError? file env.values subject arms position with
    | none => matchArmErrors file test env needs subject type arms ++ [matchUnavailable position]
    | some error => [error]
  | .range start upper position, name =>
    madeInErrors file test name position "..<" ++
    match file.rangeItem? name with
    | some item =>
      let order := match literalRangeOrder start upper with
        | some true => []
        | some false => [{
          id := .R2, position, found := .text "..<",
          message := "range start is greater than its end", fix := "put the endpoints in ascending order" }]
        | none => [{
          id := .R0, position, found := .text "..<",
          message := "dynamic ranges are supported in function bodies", fix := "construct the range inside a function" }]
      fitErrors file test env needs start item ++ fitErrors file test env needs upper item ++ order
    | none => [{
      id := .R3, position, found := .text "..<",
      message := s!"`{name}` is not a range type", fix := "use a type declared with range<Item>" }]
  | .list items position, name =>
    madeInErrors file test name position "[" ++
    match file.typeNamed? name with
    | some (t@{ body := .list item nonEmpty, .. }) =>
      (if nonEmpty && items.isEmpty then [{
        id := .L2
        message := s!"`{name}` holds one or more items, so it cannot be empty"
        position
        found := .text "["
        fix := "give it at least one item" }] else []) ++
      (if t.admits items.length then [] else [{
        id := .L7, position, found := .text "[",
        message := s!"{items.length} items are outside `{name}`'s length range",
        fix := "give the list a length within its declared range" }]) ++
      (if t.collectionLiteralOK items then [] else [{
        id := .L11, position, found := .text "[",
        message := if t.mapItems.isSome then "a map initializer needs distinct literal keys"
          else "a set initializer needs distinct scalar literals",
        fix := if t.mapItems.isSome then "write each key once as a scalar literal"
          else "write each set member once as a literal" }]) ++
      itemsErrors file test env needs items item.text
    | _ => [{
        id := .L3
        message := s!"`{name}` is not a list, so it is not written in brackets"
        position
        found := .text "["
        fix := s!"a value `{name}` can hold" }]
  | .convert target value, name =>
    let primitive := file.storedPrimitive target.text
    (if target.text == name then [] else [{
      id := .O9
      message := s!"`{target.text}(…)` gives `{target.text}`, but `{name}` is expected here"
      position := target.position
      found := .text target.text
      fix := s!"convert to `{name}`, or use the value where `{target.text}` is expected" }]) ++
    (match file.typeNamed? target.text with
     | some (destination@{ body := .list .., .. }) =>
       let allowed := (env.typeOf? file value).any fun type =>
         (file.typeNamed? type).any fun source => source.narrowsNonempty destination
       if !allowed then [{
         id := .L10, position := target.position, found := .text target.text,
         message := s!"`{target.text}` must be a compatible nonempty list type",
         fix := "use a nonempty list with the same item type and a length range that holds the source" }]
       else if !env.hasListItem value then [{
         id := .L10, position := target.position, found := .text target.text,
         message := "cannot establish that this list has an item",
         fix := "test that this list is nonempty, or convert it inside a loop over it" }]
       else []
     | _ => if primitive == "int" || primitive == "long" then conversionErrors file test env needs value primitive
       else []) ++
    [{ id := .W5, message := "a conversion belongs in a function body", position := target.position,
       found := .text target.text, fix := s!"move it into a function that unwraps `{target.text}`" }]
termination_by value _ => sizeOf value

/-- The errors inside a conversion, whose values are numbers of `primitive`
(notebook: reference/conversions): numbers that fit it, names, parts and calls
whose type is stored as it (W3), arithmetic, and conversions; nothing else (W4).
Which types a function may unwrap is checked with the function (W2, W3). -/
def conversionErrors (file : File) (test : Bool) (env : ValueScope) (needs : List String) :
    Value → String → List Error
  | .number text position, primitive =>
    if isNumeral text && decide (integerMin primitive ≤ text.toInt!) &&
        decide (text.toInt! ≤ integerMax primitive) then []
    else [{
      id := .V5
      message := s!"`{text}` does not fit `{primitive}`"
      position
      found := .text text
      fix := s!"a number from {integerMin primitive} to {integerMax primitive}" }]
  | .path head parts, primitive =>
    match env.typeOf? file (.path head parts) with
    | some type =>
      if file.storedPrimitive type == primitive then [] else [{
        id := .W3
        message := s!"`{head.text}` has type `{type}`, which is not stored as `{primitive}`, the conversion's primitive"
        position := head.position
        found := .text head.text
        fix := s!"a value of a type stored as `{primitive}`" }]
    | none => [{
        id := .O6
        message := s!"`{head.text}` is not a declared value"
        position := head.position
        found := .text head.text
        fix := "a parameter, a value declared with `let`, or a part of one" }]
  | .binary op left right, primitive =>
    (if op.op.onList || op.op.isComparison then [{
      id := .W4
      message := s!"`{op.op.symbol}` is not arithmetic, so it does not belong inside a conversion"
      position := op.position
      found := .text op.op.symbol
      fix := "`+`, `-`, `*` or `/`" }] else []) ++
      conversionErrors file test env needs left primitive ++ conversionErrors file test env needs right primitive ++
      divisionErrors file primitive op right
  | .call fn arguments, primitive =>
    match file.fnNamed? fn.text with
    | none => [{
        id := .F5
        message := s!"`{fn.text}` is not a declared function"
        position := fn.position
        found := .text fn.text
        fix := "call a declared function" }]
    | some f =>
      if f.entry then [{
        id := .F5
        message := s!"`{fn.text}` is an entry point: only what is outside Buttermilk calls it"
        position := fn.position
        found := .text fn.text
        fix := "only a `test` calls an entry point: call a function that is no entry point" }]
      else if file.storedPrimitive f.result.text != primitive then [{
        id := .W3
        message := s!"`{fn.text}` returns `{f.result.text}`, which is not stored as `{primitive}`, the conversion's primitive"
        position := fn.position
        found := .text fn.text
        fix := s!"a call that returns a type stored as `{primitive}`" }]
      else callArgsErrors file test env needs fn arguments f.params
  | .convert target value, primitive =>
    let inner := file.storedPrimitive target.text
    (if inner == primitive then [] else [{
      id := .W3
      message := s!"`{target.text}` is not stored as `{primitive}`, the outer conversion's primitive"
      position := target.position
      found := .text target.text
      fix := s!"convert to a type stored as `{primitive}`" }]) ++
    (if inner == "int" || inner == "long" then conversionErrors file test env needs value inner else [])
  | value, _ => [{
      id := .W4
      message := "only numbers, `+`, `-`, `*`, `/`, names, parts, calls and conversions are inside a conversion"
      position := value.position
      found := .text "value"
      fix := "compute it outside the conversion, bind it with `let`, and convert the name" }]
termination_by value _ => sizeOf value

private def conditionalBranchErrors (file : File) (test : Bool) (env : ValueScope) (needs : List String) :
    ConditionalBranch Value → String → List Error
  -- A joined condition's `1` or `0`, which the reader wrote.
  | ⟨none, .number ..⟩, _ => []
  | ⟨none, value⟩, type => fitErrors file test env needs value type
  | ⟨some steps, value⟩, type =>
    let (errors, bodyScope) := matchStepErrors file test env needs value type steps
    errors ++ fitErrors file test bodyScope needs value type
termination_by branch _ => sizeOf branch

/-- Check each arm with just its tag's parts in scope and the match's expected type. -/
def matchArmErrors (file : File) (test : Bool) (env : ValueScope) (needs : List String) (subject : Name) (type : String) :
    List (MatchArm Value) → List Error
  | [] => []
  | ⟨armTag, none, value⟩ :: arms =>
    fitErrors file test (env.select file subject armTag) needs value type ++
      matchArmErrors file test env needs subject type arms
  | ⟨armTag, some steps, value⟩ :: arms =>
    let (errors, bodyScope) := matchStepErrors file test (env.select file subject armTag) needs value type steps
    errors ++ fitErrors file test bodyScope needs value type ++ matchArmErrors file test env needs subject type arms
termination_by arms => sizeOf arms

/-- Check an arm's steps under the enclosing function's needs and return the
scope of the arm's final expression. -/
def matchStepErrors (file : File) (test : Bool) (env : ValueScope) (needs : List String)
    (result : Value) (resultType : String) : List Step → List Error × ValueScope
  | [] => ([], env)
  | .bind name type value :: steps =>
    let scope := env.bind name.text type.text
    let (errors, out) := matchStepErrors file test scope needs result resultType steps
    let typeErrors := letTypeErrors file type
    ((lowerNameError? .V1 "a value name" name.text name.position).toList ++
      dupErrors env.values name ++ typeErrors ++
      (if typeErrors.isEmpty then fitErrors file test env needs value type.text else []) ++
      armLocalErrors file scope name steps result resultType ++ errors, out)
  | .ask name type platform operation arguments :: steps =>
    let scope := if name.text == "_" then env else env.bind name.text type.text
    let (errors, out) := matchStepErrors file test scope needs result resultType steps
    (askNameErrors env.values name ++ letTypeErrors file type ++
      needCallErrors file needs platform operation ++ callErrors file env platform operation arguments ++
      askErrors file platform operation type ++ armLocalErrors file scope name steps result resultType ++ errors, out)
  | .call platform operation arguments :: steps =>
    let (errors, out) := matchStepErrors file test env needs result resultType steps
    (needCallErrors file needs platform operation ++ callErrors file env platform operation arguments ++
      dropErrors file platform operation ++ errors, out)
termination_by steps => sizeOf steps

/-- The errors in a list's items, each at the item type. -/
def itemsErrors (file : File) (test : Bool) (env : ValueScope) (needs : List String) : List Value → String → List Error
  | [], _ => []
  | v :: vs, type => fitErrors file test env needs v type ++ itemsErrors file test env needs vs type
termination_by values _ => sizeOf values

/-- The errors in parts given for the parts declared: the same names, in order, each
value fitting its part's type (V3, V5). -/
def fieldsErrors (file : File) (test : Bool) (env : ValueScope) (needs : List String) :
    List (Name × Value) → List PartDecl → Position → List Error
  | [], [], _ => []
  | (given, value) :: fields, part :: parts, position =>
    if given.text == part.name.text then
      fitErrors file test env needs value part.type.text ++ fieldsErrors file test env needs fields parts position
    else [{
      id := .V3
      message := s!"expected the part `{part.name.text}` here"
      position := given.position
      found := .text given.text
      fix := s!"`{part.name.text} = …`, the parts in their declared order" }]
  | [], part :: _, position => [{
      id := .V3
      message := s!"the part `{part.name.text}` is missing"
      position
      found := .text ")"
      fix := s!"give every part, in order, including `{part.name.text} = …`" }]
  | (given, _) :: _, [], _ => [{
      id := .V3
      message := s!"`{given.text}` is not a part here"
      position := given.position
      found := .text given.text
      fix := "remove it" }]
termination_by fields _ _ => sizeOf fields

/-- The errors in a call's values (F6): one for each parameter, in order, each
fitting its type. -/
def callArgsErrors (file : File) (test : Bool) (env : ValueScope) (needs : List String) (fn : Name) :
    List Value → List ParamDecl → List Error
  | [], [] => []
  | value :: values, param :: params =>
    fitErrors file test env needs value param.type.text ++ callArgsErrors file test env needs fn values params
  | [], param :: _ => [{
      id := .F6
      message := s!"`{fn.text}` needs a value for `{param.name.text}`"
      position := fn.position
      found := .text fn.text
      fix := "one value for each parameter, in order" }]
  | value :: _, [] => [{
      id := .F6
      message := s!"`{fn.text}` takes no more values"
      position := value.position
      found := .text "("
      fix := "one value for each parameter, in order" }]
termination_by values _ => sizeOf values
end

/-- A value declaration's own errors: its type, a primitive (T2) or not declared
(V4), or its value not fitting it; then its name (V1). -/
def valueErrors (file : File) (v : ValueDecl) : List Error :=
  (if isPrimitive v.type.text then [{
      id := .T2
      message := "a value's type must be a declared type, not a primitive"
      position := v.type.position
      found := .text v.type.text
      fix := "a declared type, such as `Celsius` for `type Celsius: int`" }]
    else if !isDeclared file v.type.text then [{
      id := .V4
      message := s!"`{v.type.text}` is not a declared type"
      position := v.type.position
      found := .text v.type.text
      fix := s!"declare it, `type {v.type.text}: int`, or use a declared type" }]
    else fitErrors file false { values := [] } [] v.value v.type.text) ++
  (lowerNameError? .V1 "a value name" v.name.text v.name.position).toList
-- #endregion values

-- #region ops
/-- The errors in a parameter's name (O5): `_`, or a valid name. A parameter may
hide a top-level value. -/
def paramErrors (param : Name) : List Error :=
  if param.text == "_" then []
  else (lowerNameError? .O5 "a parameter name" param.text param.position).toList

/-- Each place an operation's result reads `_` (O5): `_` names a parameter that is
never read. -/
def underscoreErrors (body : Value) : List Error :=
  (body.heads.filter (·.text == "_")).map fun head => {
    id := .O5
    message := "`_` is a parameter that is never read"
    position := head.position
    found := .text "_"
    fix := "give the parameter a name, and read it by that name" }

/-- The errors in an `op` line (O1, O2, O5, and its result's): its type, then
whether the type allows its form, then its parameters and result. -/
def opErrors (file : File) (d : OpDecl) : List Error :=
  match file.typeNamed? d.type.text with
  | none => [{
      id := .O1
      message := s!"`{d.type.text}` is not a declared type"
      position := d.type.position
      found := .text d.type.text
      fix := s!"declare it, `type {d.type.text}: int`, or use a declared type" }]
  | some t =>
    match t.body, d.form with
    | .stored r, .short ops =>
      if r.text == "int" then
        (ops.filter (·.op.onList)).map fun o => {
          id := .O2
          message := s!"`{d.type.text}` is no list, so it has no `{o.op.symbol}`"
          position := o.position
          found := .text o.op.symbol
          fix := "+, -, *, /, <, <=, >, >=, ==, or !=" }
      else if r.text == "long" then
        (ops.filter (fun o => !((o.op == .plus || o.op == .minus || o.op == .divide || o.op == .times) || o.op.isComparison))).map fun o => {
          id := .O2
          message := s!"`{o.op.symbol}` is unavailable for a long-backed type"
          position := o.position
          found := .text o.op.symbol
          fix := "+, -, *, /, <, <=, >, >=, ==, or !=" }
      else if r.text == "string" then
        (ops.filter (!·.op.isEquality)).map fun o => {
          id := .O2
          message := s!"`{d.type.text}` is stored as `string`, so its operators are `==` and `!=`"
          position := o.position
          found := .text o.op.symbol
          fix := "==, or !=" }
      else [{
        id := .O2
        message := s!"`{d.type.text}` is stored as `{r.text}`, which has no operations"
        position := (ops.head?.map (·.position)).getD d.type.position
        found := .text ((ops.head?.map (·.op.symbol)).getD d.type.text)
        fix := s!"remove the `op` line, or store `{d.type.text}` as `int`" }]
    | .parts _, .defined op left right body =>
      (if op.op.isComparison || op.op.onList || op.op == .divide || op.op == .times then [{
        id := .O2, message := "comparisons, division and list operations take the short form",
        position := op.position, found := .text op.op.symbol, fix := "declare it on a type that supports this operation" }]
        else []) ++ paramErrors left ++ paramErrors right ++
        (if left.text == right.text && left.text != "_" then [{
          id := .O5
          message := s!"`{right.text}` is already the first parameter"
          position := right.position
          found := .text right.text
          fix := "a different name for each parameter" }] else []) ++
        underscoreErrors body ++ fitErrors file false [(left.text, d.type.text), (right.text, d.type.text)] [] body d.type.text
    | .stored _, .defined op .. => [{
        id := .O2
        message := s!"`{d.type.text}` is stored as a primitive, so it takes the short form"
        position := d.type.position
        found := .text d.type.text
        fix := s!"op {d.type.text}: {op.op.symbol}" }]
    | .parts _, .short ops => [{
        id := .O2
        message := s!"`{d.type.text}` has parts, so each operation is defined"
        position := d.type.position
        found := .text d.type.text
        fix := s!"op {d.type.text}: {(ops.head?.map (·.op.symbol)).getD "+"} (a, b) = (…)" }]
    | .list _ nonEmpty, .short ops =>
      (ops.filter (!·.op.grantedOnList)).map (fun o => {
          id := .O2
          message := if o.op == .append then "append is defined as a list method"
            else s!"`{d.type.text}` is a list, so its `op` grants are `first` and `==`"
          position := o.position
          found := .text o.op.symbol
          fix := if o.op == .append then "import std.lists { appendItem } and call it from a method"
            else "grant `first` on a nonempty list, or `==` for an emptiness check" }) ++
      (if nonEmpty then [] else (ops.filter (·.op == .first)).map fun o => {
          id := .L4
          message := s!"`{d.type.text}` may be empty, so it has no `first`"
          position := o.position
          found := .text "first"
          fix := "make it one or more, `list<…>+`, or remove `first`" })
    | .range _, _ => [{
        id := .O2, position := d.type.position, found := .text d.type.text,
        message := "range types do not declare operations", fix := "remove the op declaration" }]
    | .list .., .defined .. => [{
        id := .O2
        message := s!"`{d.type.text}` is a list, so it takes the short form"
        position := d.type.position
        found := .text d.type.text
        fix := s!"op {d.type.text}: first" }]
    | .choices _, .short ops =>
      (ops.filter (!·.op.isEquality)).map fun o => {
          id := .O2
          message := s!"`{d.type.text}` has choices, so its operators are `==` and `!=`"
          position := o.position
          found := .text o.op.symbol
          fix := "==, or !=" }
    | .choices _, .defined .. => [{
        id := .O2
        message := s!"`{d.type.text}` has choices, so it takes the short form, with `==` and `!=`"
        position := d.type.position
        found := .text d.type.text
        fix := "remove this line" }]

/-- Each operation as declared: its type, the operation, and where it is written. -/
def File.opSyms (file : File) : List ((String × Op) × Position) :=
  file.ops.flatMap fun d => d.symbols.map fun o => ((d.type.text, o.op), o.position)

/-- An operation a type declares again (O3), each after its first. -/
def opRepeats : List ((String × Op) × Position) → List ((String × Op) × Position) → List Error
  | _, [] => []
  | seen, ((type, op), position) :: rest =>
    match seen.find? (·.1 == (type, op)) with
    | some (_, first) =>
      { id := .O3
        message := s!"`{type}` already declares `{op.symbol}` at {first.line}:{first.column}"
        position
        found := .text op.symbol
        fix := s!"remove this `{op.symbol}`" } :: opRepeats seen rest
    | none => opRepeats (seen ++ [((type, op), position)]) rest
-- #endregion ops

-- #region cycles
/-- Whether a node can be worked out given the nodes in `known`: everything it
depends on is known, or depends on nothing. -/
def canResolve (file : File) (known : List Node) (n : Node) : Bool :=
  (n.deps file).all fun d => known.contains d || (d.deps file).isEmpty

/-- The file's nodes that can be worked out: from those in `known`, add every node
that can be worked out given them, until none is added. -/
def resolvedFrom (file : File) (known : List Node) : List Node :=
  let added := file.nodes.filter (fun n => !known.contains n && canResolve file known n)
  if added = [] then known else resolvedFrom file (known ++ added)
termination_by file.nodes.filter (fun n => !known.contains n) |>.length
decreasing_by
  apply unknown_shrinks _ _ _ _ (by assumption)
  intro x hx
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hx
  exact ⟨hx.1, hx.2.1⟩

/-- The file's nodes that do not depend on themselves (O8). -/
def resolved (file : File) : List Node := resolvedFrom file []

/-- How a node is written in a message: a value's name, or `+` of `Point`. -/
def Node.show : Node → String
  | .value name => name
  | .op type o => s!"`{o.symbol}` of {type}"
  | .fn name => name

/-- Where a node is declared. -/
def Node.position (file : File) : Node → Position
  | .value name => ((file.values.find? (·.name.text == name)).map (·.name.position)).getD ⟨1, 1⟩
  | .op type wanted =>
    ((file.ops.findSome? fun d =>
      match d.form with
      | .defined o .. => if d.type.text == type && o.op == wanted then some o.position else none
      | .short _ => none)).getD ⟨1, 1⟩
  | .fn name => ((file.fnNamed? name).map (·.name.position)).getD ⟨1, 1⟩

/-- From a node that cannot be worked out, follow what it depends on that cannot be
worked out either, until a node comes back: the loop, starting where it first
appears in the file. -/
def findLoop (file : File) (unresolved : List Node) (start : Node) : List Node :=
  let next := fun (n : Node) =>
    (n.deps file).find? fun d => unresolved.contains d && !(d.deps file).isEmpty
  let rec walk : Nat → Node → List Node → List Node
    | 0, _, path => path
    | fuel + 1, n, path =>
      match path.idxOf? n with
      | some i => path.drop i
      | none =>
        match next n with
        | some d => walk fuel d (path ++ [n])
        | none => path ++ [n]
  let loop := walk (file.nodes.length + 1) start []
  let firstIndex := fun (n : Node) => (file.nodes.idxOf? n).getD file.nodes.length
  match loop.zipIdx.foldl (fun best (n, i) =>
      match best with
      | some (m, _) => if firstIndex n < firstIndex m then some (n, i) else best
      | none => some (n, i)) none with
  | some (_, i) => loop.drop i ++ loop.take i
  | none => [start]

/-- The O8 error for a loop. -/
def loopError (file : File) (loop : List Node) : Error :=
  let first := loop.head?.getD (.value "")
  let names := loop.map (·.show) ++ [first.show]
  { id := .O8
    message := s!"`{first.show}` depends on itself: {" → ".intercalate names}"
    position := first.position file
    found := .text (match first with | .value name => name | .op _ o => o.symbol | .fn name => name)
    fix := "break the loop, so that one of these does not depend on the others" }

/-- Loops not already seen. -/
def newLoops : List (List Node) → List (List Node) → List (List Node)
  | _, [] => []
  | seen, loop :: loops =>
    if seen.contains loop then newLoops seen loops else loop :: newLoops (loop :: seen) loops

/-- The O8 errors: one for each loop among the nodes that cannot be worked out. -/
def loopErrors (file : File) : List Error :=
  let done := resolved file
  let unresolved := file.nodes.filter (fun n => !done.contains n)
  match unresolved with
  | [] => []
  | n :: rest =>
    let first := findLoop file unresolved n
    (first :: newLoops [first] (rest.map (findLoop file unresolved))).map (loopError file)
-- #endregion cycles

-- #region main
/-- An error for a name no value had yet, when `main` declares it later: M10 in
place of O6. -/
def laterError (later : List Name) (e : Error) : Error :=
  match e.id, e.found with
  | .O6, .text name =>
    match later.find? (·.text == name) with
    | some decl => { e with
        id := .M10
        message := s!"`{name}` is declared later in `main`, at {decl.position.line}:{decl.position.column}"
        fix := s!"move `let {name}` before this line" }
    | none => e
  | _, _ => e

/-- The names `main` declares in these steps. -/
def boundNames (steps : List Step) : List Name :=
  steps.filterMap fun | .bind name .. => some name | .ask name .. => some name | .call .. => none

/-- The errors in `main`'s steps, in order, with `needs` its needs and `env` the
values it has declared so far (V1, M11, T2, V4, the value's own, M4, M6, M8, M9,
M10). -/
def stepsErrors (file : File) (needs : List String) (result : String) (returnValue : Value) :
    List (String × String) → List Step → List Error
  | env, [] => fitErrors file false env needs returnValue result
  | env, .bind name type value :: steps =>
    (lowerNameError? .V1 "a value name" name.text name.position).toList ++
      (if (env.map (·.1)).contains name.text then [{
        id := .M11
        message := s!"`{name.text}` is already declared in `main`"
        position := name.position
        found := .text name.text
        fix := "a different name" }] else []) ++
      (if isPrimitive type.text then [{
          id := .T2
          message := "a value's type must be a declared type, not a primitive"
          position := type.position
          found := .text type.text
          fix := "a declared type, such as `Celsius` for `type Celsius: int`" }]
        else if !isDeclared file type.text then [{
          id := .V4
          message := s!"`{type.text}` is not a declared type"
          position := type.position
          found := .text type.text
          fix := s!"declare it, `type {type.text}: int`, or use a declared type" }]
        else (fitErrors file false env needs value type.text).map (laterError (boundNames steps))) ++
      stepsErrors file needs result returnValue ((name.text, type.text) :: env) steps
  | env, .call contract operation arguments :: steps =>
    (if !(file.contractNamed? contract.text).isSome then [{
        id := .M4
        message := s!"`{contract.text}` is not a platform with operations to call"
        position := contract.position
        found := .text contract.text
        fix := s!"declare it, `platform {contract.text} \{ fn {operation.text}(value: any): unit }`" }]
      else if !needs.contains contract.text then [{
        id := .M6
        message := s!"`main` uses `{contract.text}` but does not need it"
        position := contract.position
        found := .text contract.text
        fix := s!"add it: `needs \{ {contract.text} }`" }]
      else []) ++
      (callErrors file env contract operation arguments).map (laterError (boundNames steps)) ++
      dropErrors file contract operation ++
      stepsErrors file needs result returnValue env steps
  | env, .ask name type contract operation arguments :: steps =>
    askNameErrors env name ++
      letTypeErrors file type ++ needCallErrors file needs contract operation ++
      (callErrors file env contract operation arguments).map (laterError (boundNames steps)) ++
      askErrors file contract operation type ++
      stepsErrors file needs result returnValue (askScope env name.text type.text) steps

/-- A need's own error (M4): it is a declared contract. -/
def needErrors (file : File) (need : Name) : List Error :=
  if (file.contractNamed? need.text).isSome then [] else [{
    id := .M4
    message := s!"`{need.text}` is not a platform with operations to call"
    position := need.position
    found := .text need.text
    fix := if file.platforms.any (·.name.text == need.text) then
        s!"remove it from `needs`: `{need.text}` has only types, which an entry point takes or returns"
      else s!"declare it, `platform {need.text} \{ fn print(value: any): unit }`" }]

/-- A function's parameter's errors: its name (V1), then its type (F3). -/
def fnParamErrors (file : File) (p : ParamDecl) : List Error :=
  (lowerNameError? .V1 "a parameter name" p.name.text p.name.position).toList ++
    (if isDeclared file p.type.text then [] else [{
      id := .F3
      message := s!"`{p.type.text}` is not a declared type"
      position := p.type.position
      found := .text p.type.text
      fix := s!"declare it, `type {p.type.text}: int`, or use a declared type" }])

/-- Whether a type is a program's exit code (M3). -/
def exitCodeType (file : File) (name : String) : Bool :=
  (file.platformDir? name == some .out || file.platformDir? name == some .inOut) &&
    match file.typeNamed? name with
    | some { body := .stored r, .. } => r.text == "int"
    | _ => false

theorem exitCodeType_iff (file : File) (name : String) :
    exitCodeType file name = true ↔ ExitCodeType file name := by
  unfold exitCodeType ExitCodeType
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  apply and_congr Iff.rfl
  cases h : file.typeNamed? name with
  | none => simp
  | some t =>
    obtain ⟨tn, body⟩ := t
    cases body <;> simp

/-- The errors in a function's name: a value's (V1); for a type's function, also its
type the program's own (F8), no entry point (F9), and no part's name (F10). -/
def fnNameErrors (file : File) (f : FnDecl) : List Error :=
  if f.method then
    match f.params with
    | [] => [{
        id := .F8
        message := s!"`{f.name.text}` names no value it belongs to"
        position := f.name.position
        found := .text f.name.text
        fix := "fn (money: Money) doubled(): Money { … }" }]
    | recv :: _ =>
      let t := recv.type.text
      (if methodKey t f.short == f.name.text then [] else [{
        id := .F8
        message := s!"`{f.name.text}` is not named after `{t}`"
        position := f.name.position
        found := .text f.name.text
        fix := s!"fn ({recv.name.text}: {t}) {f.short}(…)" }]) ++
      (lowerNameError? .V1 "a function name" f.short f.name.position).toList ++
      (if file.platformDir? t == none && !builtinNames.contains t then [] else [{
        id := .F8
        message := s!"`{t}` is not the program's own type, so it has no functions of its own"
        position := recv.type.position
        found := .text t
        fix := "turn it into a type of your own first, or write a plain function" }]) ++
      (if f.entry then [{
        id := .F9
        message := s!"`{f.short}` belongs to `{t}`, so it is not an entry point"
        position := f.name.position
        found := .text f.short
        fix := "remove `entry`, and call it from an entry point" }] else []) ++
      (if (file.memberNames t).contains f.short then [{
        id := .F10
        message := s!"`{t}` already has a part `{f.short}`"
        position := f.name.position
        found := .text f.short
        fix := "a different name" }] else [])
  else (lowerNameError? .V1 "a function name" f.name.text f.name.position).toList

/-- Check each literal at its source position. -/
def clauseLiteralErrors (representation : String) (n : Name) : List Error :=
  if isNumeral n.text && decide (integerMin representation ≤ n.text.toInt!) && decide (n.text.toInt! ≤ integerMax representation)
  then [] else
    [{ id := .K3, position := n.position, found := .text n.text,
       message := s!"the comparison literal must fit `{representation}`",
       fix := s!"a number from {integerMin representation} to {integerMax representation}" }]

def clauseErrors (representation subject : String) (parameter : Option String) : Option Predicate → List Error
  | none => []
  | some c =>
    (if c.subject.text == subject then [] else
      [{ id := .K2, position := c.subject.position, found := .text c.subject.text,
         message := s!"expected `{subject}` in this clause", fix := subject }]) ++
    c.offsets.flatMap (fun o => clauseLiteralErrors representation o.amount) ++
    (match c.parameter with
     | none => clauseLiteralErrors representation ⟨c.literal, c.position⟩
     | some n =>
       if parameter == some n.text then [] else
         [{ id := .K2, position := n.position, found := .text n.text,
            message := "expected the input parameter with the same type as the result",
            fix := "use the parameter of the result type or an integer literal" }])

/-- A requirement of a function whose parameters are not one: it names an integer
parameter, and its literals fit that parameter's representation. -/
def namedRequirementErrors (file : File) (f : FnDecl) (ps : List ParamDecl) (c : Predicate) : List Error :=
  match ps.find? (·.name.text == c.subject.text) with
  | some p =>
    if intBacked file p.type.text then
      clauseErrors (file.integerStorage p.type.text) p.name.text none (some c)
    else [{ id := .K1, position := c.subject.position, found := .text c.subject.text,
            message := s!"`{c.subject.text}` is not stored as an integer, so a requirement cannot name it",
            fix := "name a parameter stored as `int` or `long`" }]
  | none => [{ id := .K2, position := c.subject.position, found := .text c.subject.text,
               message := s!"`{c.subject.text}` is not a parameter of `{f.name.text}`",
               fix := "name one of the function's parameters" }]

private def mixedRequirementErrors (file : File) (f : FnDecl) (c : Predicate) : List Error :=
  if c.sumField.isSome then
    if sumClauseOK file f c then [] else
      [{ id := .K2, position := c.subject.position, found := .text c.subject.text,
         message := "expected a bound on the receiver field plus the integer parameter",
         fix := "compare the sum of same-typed integers to an integer literal using >= or <=" }]
  else namedRequirementErrors file f f.params c

/-- A requirement in a function with field ranges: a field of a parameter stored as
an integer, or an integer parameter, compared with a literal. -/
def rangeRequirementErrors (file : File) (f : FnDecl) (c : Predicate) : List Error :=
  if c.sumField.isSome then mixedRequirementErrors file f c
  else if let some literal := c.fieldLiteral then
    let bad : List Error := [{
      id := .K2
      position := c.position
      found := .text c.subject.text
      message := "expected a literal matching the field's type"
      fix := "compare the field with a text literal or a choice value of its declared type" }]
    if (c.comparison == .eq || c.comparison == .ne) && contractLiteral literal then
      match fieldLiteralType file f c with
      | some ty => fitErrors file true ([] : List (String × String)) [] literal ty
      | none => bad
    else bad
  else match c.field with
  | some field =>
    match requirementFieldType file f.params c with
    | some ty => clauseErrors (file.integerStorage ty) c.subject.text none (some c)
    | none =>
      let written := String.intercalate "." (c.subject.text :: (field :: c.fieldTail).map (·.text))
      [{ id := .K2, position := field.position, found := .text written,
         message := s!"`{written}` is not a field stored as an integer of a parameter of `{f.name.text}`",
         fix := "name a parameter's field stored as `int` or `long`" }]
  | none => namedRequirementErrors file f f.params c

private def fieldEqualityErrors (file : File) (f : FnDecl) (c : Predicate) : List Error :=
  if fieldClauseOK file f c then [] else
    [{ id := .K2, position := c.subject.position, found := .text c.subject.text,
       message := "field equality requires matching result and input field types",
       fix := "compare fields of the same named type in a pure function" }]

/-- A guarantee in a function with field ranges: a field of the result stored as an
integer, or an integer result, compared with a literal. -/
def rangeGuaranteeErrors (file : File) (f : FnDecl) (c : Predicate) : List Error :=
  if c.fields.isSome then fieldEqualityErrors file f c
  else match c.field with
  | some field =>
    match guaranteeFieldType file f c with
    | some ty => clauseErrors (file.integerStorage ty) "result" none (some c)
    | none =>
      [{ id := .K2, position := field.position, found := .text ("result." ++ field.text),
         message := s!"`{f.result.text}` has no field `{field.text}` stored as an integer",
         fix := "name a field of the result stored as `int` or `long`" }]
  | none =>
    if intBacked file f.result.text then
      clauseErrors (file.integerStorage f.result.text) "result" none (some c)
    else
      [{ id := .K1, position := c.subject.position, found := .text c.subject.text,
         message := s!"`{f.result.text}` is not stored as an integer, so a guarantee cannot compare it",
         fix := "name one of its fields: ensures result.side >= 0" }]

/-- Reject unsupported signatures before checking the subjects. -/
def specificationErrors (file : File) (f : FnDecl) : List Error :=
  let bad : List Error := [{
    id := .K1, position := f.name.position, found := .text f.name.text,
    message := "function clauses need a pure function with one integer parameter and an integer result",
    fix := "use a non-entry function with one parameter and both types stored as `int`" }]
  let mixed := usesMixedRequirements file f
  if usesFieldRanges file f then
    (if f.entry then
      [{ id := .K1, position := f.name.position, found := .text f.name.text,
         message := "an entry point cannot carry clauses",
         fix := "move the clauses to a function the entry point calls" }]
     else []) ++
      f.pre.flatMap (rangeRequirementErrors file f) ++ f.post.flatMap (rangeGuaranteeErrors file f)
  else if mixed || f.post.any (·.fields.isSome) then
    (if mixed then f.pre.flatMap (mixedRequirementErrors file f)
     else if f.pre.isEmpty then [] else bad) ++
    f.post.flatMap (fieldEqualityErrors file f)
  else if !f.pre.isEmpty || !f.post.isEmpty then
    match f.params with
    | [p] =>
      if !f.entry && intBacked file p.type.text && intBacked file f.result.text then
        f.pre.flatMap (fun c => clauseErrors (file.integerStorage p.type.text) p.name.text none (some c)) ++
          f.post.flatMap (fun c => clauseErrors (file.integerStorage f.result.text) "result"
            (if p.type.text == f.result.text then some p.name.text else none) (some c))
      else bad
    | ps =>
      if !f.entry && intBacked file f.result.text then
        f.pre.flatMap (namedRequirementErrors file f ps) ++
          f.post.flatMap (fun c => clauseErrors (file.integerStorage f.result.text) "result"
            (relationalParameter f c) (some c))
      else bad
  else []

/-- The errors in a function, in order: its name (V1, F7), `main`'s kind and result
(M14, M3), its parameters (F1, V1, F3, F2), its result (F3), its needs (F4, M4, M5),
its steps and what it returns, then each need it does not use (M7). -/
def fnErrors (file : File) (f : FnDecl) : List Error :=
  fnNameErrors file f ++
  (if (file.values.map (·.name.text)).contains f.name.text then [{
    id := .F7
    message := s!"`{f.name.text}` is already a value's name"
    position := f.name.position
    found := .text f.name.text
    fix := "a different name" }] else []) ++
  (if f.name.text == "main" && (!f.entry || 1 < f.params.length) then [{
    id := .M14
    message := "`main` is an entry point that takes at most one parameter"
    position := f.name.position
    found := .text f.name.text
    fix := "entry fn main(), or entry fn main(arguments: Arguments)" }] else []) ++
  (if f.name.text == "main" && !exitCodeType file f.result.text then [{
    id := .M3
    message := s!"`main` returns the program's exit code, an `out` platform type stored as `int`, not `{f.result.text}`"
    position := f.result.position
    found := .text f.result.text
    fix := "declare one, `platform Process { out type ExitCode: int }`, and return it" }] else []) ++
  (if !f.entry && f.params.isEmpty then [{
    id := .F1
    message := s!"`{f.name.text}` takes nothing, so it always gives the same value"
    position := f.name.position
    found := .text f.name.text
    fix := s!"declare it as a value, `let {f.name.text}: {f.result.text} = …`" }] else []) ++
  walk (·.name) (fnParamErrors file) .F2 "parameter" [] f.params ++
  (if isDeclared file f.result.text then [] else [{
    id := .F3
    message := s!"`{f.result.text}` is not a declared type"
    position := f.result.position
    found := .text f.result.text
    fix := s!"declare it, `type {f.result.text}: int`, or use a declared type" }]) ++
  (if !f.entry && !f.needs.isEmpty then [{
    id := .F4
    message := s!"`{f.name.text}` is no entry point, so it needs nothing"
    position := (f.needs.head?.map (·.position)).getD f.name.position
    found := .text ((f.needs.head?.map (·.text)).getD "needs")
    fix := s!"remove its needs, or make it an entry point: `entry fn {f.name.text}`" }] else []) ++
  walk id (needErrors file) .M5 "need" [] f.needs ++
  specificationErrors file f ++
  stepsErrors file (f.needs.map (·.text)) f.result.text f.returnValue f.scope f.steps ++
  ((f.needs.filter fun n => !(f.calledPlatforms file).contains n.text).map fun n => {
    id := .M7
    message := s!"`{f.name.text}` needs `{n.text}` but never uses it"
    position := n.position
    found := .text n.text
    fix := s!"remove `{n.text}` from `needs`" })

/-- Each `main` after the first (M2). -/
def mainRepeats (file : File) : List Error :=
  match file.mains with
  | [] => []
  | first :: rest => rest.map fun m => {
      id := .M2
      message := s!"`main` is already declared at {first.name.position.line}:{first.name.position.column}"
      position := m.name.position
      found := .text m.name.text
      fix := "remove this `main`" }
-- #endregion main

/-- A value given in an answer fits its parameter's type: as a call's value for
`any` (M9), and as any value of the type otherwise. -/
def answerArgErrors (file : File) (env : List (String × String)) (type : String) (v : Value) :
    List Error :=
  if type == "any" then argErrors file env type v else fitErrors file true env [] v type

/-- The errors in a test's answer: its platform (M4) and operation (M8), which returns
a value (X5); a value for each parameter (M9); and its answer, of the operation's
result. -/
def answerErrors (file : File) (env : List (String × String)) (contract operation : Name)
    (arguments : List Value) (value : Value) : List Error :=
  match file.contractNamed? contract.text with
  | none => [{
      id := .M4
      message := s!"`{contract.text}` is not a platform with operations to call"
      position := contract.position
      found := .text contract.text
      fix := "a platform the program declares, with this operation" }]
  | some c =>
    match c.opNamed? operation.text with
    | none => [{
        id := .M8
        message := s!"`{contract.text}` has no operation `{operation.text}`"
        position := operation.position
        found := .text operation.text
        fix := s!"one of the operations of `{contract.text}`: {", ".intercalate (c.ops.map (·.name.text))}" }]
    | some o =>
      if o.result.text == "unit" then [{
        id := .X5
        message := s!"`{contract.text}.{operation.text}` returns nothing, so it takes no answer"
        position := operation.position
        found := .text operation.text
        fix := "remove this answer: the call is recorded as it is" }]
      else
        (if o.params.length == arguments.length then
          (o.params.zip arguments).flatMap fun pa => answerArgErrors file env pa.1.type.text pa.2
        else [{
          id := .M9
          message := s!"`{contract.text}.{operation.text}` takes {o.params.length} values, not {arguments.length}"
          position := operation.position
          found := .text operation.text
          fix := s!"{contract.text}.{operation.text}({", ".intercalate (o.params.map (·.name.text))}) returns …" }]) ++
        fitErrors file true env [] value o.result.text

-- #region tests
/-- The errors in a test's lines (notebook: reference/tests), with `env` its values
so far and `ran` whether it has called its entry point: each `let` as in a function,
checked as the platform sees the file (B2); then its one call (X2), to an entry point
(F5, X2) other than `main` (X3), with a value for each parameter (F6). -/
def testLinesErrors (file : File) (test : Name) :
    List (String × String) → Bool → List TestLine → List Error
  | _, ran, [] => if ran then [] else [{
      id := .X2
      message := "a test must call an entry point"
      position := test.position
      found := .text test.text
      fix := "end the test with a call, such as `handle(…)`" }]
  | env, ran, .bind name type value :: lines =>
    (lowerNameError? .V1 "a value name" name.text name.position).toList ++
      (if (env.map (·.1)).contains name.text then [{
        id := .M11
        message := s!"`{name.text}` is already declared in the test"
        position := name.position
        found := .text name.text
        fix := "a different name" }] else []) ++
      (if isPrimitive type.text then [{
          id := .T2
          message := "a value's type must be a declared type, not a primitive"
          position := type.position
          found := .text type.text
          fix := "a declared type, such as `Celsius` for `type Celsius: int`" }]
        else if !isDeclared file type.text then [{
          id := .V4
          message := s!"`{type.text}` is not a declared type"
          position := type.position
          found := .text type.text
          fix := s!"declare it, `type {type.text}: int`, or use a declared type" }]
        else fitErrors file true env [] value type.text) ++
      testLinesErrors file test ((name.text, type.text) :: env) ran lines
  | env, ran, .run fn arguments :: lines =>
    (if ran then [{
        id := .X2
        message := "a test can have only one call to an entry point"
        position := fn.position
        found := .text fn.text
        fix := "move this call into a test of its own" }] else []) ++
      (match file.fnNamed? fn.text with
        | none => [{
            id := .F5
            message := s!"`{fn.text}` is not a declared function"
            position := fn.position
            found := .text fn.text
            fix := "call a declared entry point" }]
        | some f =>
          if !f.entry then [{
            id := .X2
            message := "a test must call an entry point"
            position := fn.position
            found := .text fn.text
            fix := s!"call an entry point: `{fn.text}` is not one" }]
          else callArgsErrors file true env [] fn arguments f.params) ++
      testLinesErrors file test env true lines
  | env, ran, .answer contract operation arguments value :: lines =>
    (if ran then [{
        id := .X2
        message := "an answer comes before the test's call to its entry point"
        position := contract.position
        found := .text contract.text
        fix := "move it before the call" }] else []) ++
      answerErrors file env contract operation arguments value ++
      testLinesErrors file test env ran lines

/-- A test's own errors: its name (V1), then its lines. -/
def testErrors (file : File) (t : TestDecl) : List Error :=
  (lowerNameError? .V1 "a test name" t.name.text t.name.position).toList ++
    testLinesErrors file t.name [] false t.lines

/-- The errors in the file's tests: each test's own, and each name a test already
has (X1). -/
def testsErrors (file : File) : List Error :=
  walk (·.name) (testErrors file) .X1 "test" [] file.tests
-- #endregion tests

-- #region contracts
/-- A contract's parameter's errors: its name (V1), then its type (C5). -/
def contractParamErrors (file : File) (p : ParamDecl) : List Error :=
  (lowerNameError? .V1 "a parameter name" p.name.text p.name.position).toList ++
    (if p.type.text == "any" || isDeclared file p.type.text then [] else [{
      id := .C5
      message := s!"`{p.type.text}` is not `any` or a declared type"
      position := p.type.position
      found := .text p.type.text
      fix := s!"`any`, or declare it, `type {p.type.text}: int`" }])

/-- A contract's operation's errors: its name (V1), its parameters, each named once
(C3), then what it returns (C4). -/
def contractOpErrors (file : File) (o : ContractOpDecl) : List Error :=
  (lowerNameError? .V1 "an operation name" o.name.text o.name.position).toList ++
    walk (·.name) (contractParamErrors file) .C3 "parameter" [] o.params ++
    (if o.result.text == "unit" || isDeclared file o.result.text then [] else [{
      id := .C4
      message := s!"an operation returns `unit` or a declared type, not `{o.result.text}`"
      position := o.result.position
      found := .text o.result.text
      fix := s!"unit, or declare it: `type {o.result.text}: …`" }])

/-- A platform declares something (C6): a type or an operation. -/
def platformEmptyErrors (p : PlatformDecl) : List Error :=
  if p.items.isEmpty then [{
    id := .C6
    message := s!"`{p.name.text}` declares nothing"
    position := p.name.position
    found := .text p.name.text
    fix := "what it provides: `in type Request: (body: Body)`, or `fn print(value: any): unit`" }]
  else []

/-- A platform's own errors, as what Buttermilk calls: its name (T3, C1), then its
operations, each named once (C2). -/
def contractErrors (file : File) (c : ContractDecl) : List Error :=
  (typeNameError? c.name.text c.name.position).toList ++
    (if builtinNames.contains c.name.text || (file.types.map (·.name.text)).contains c.name.text then [{
      id := .C1
      message := s!"`{c.name.text}` is built in, or already a type's name, so a platform cannot take it"
      position := c.name.position
      found := .text c.name.text
      fix := "a different name" }] else []) ++
    walk (·.name) (contractOpErrors file) .C2 "operation" [] c.ops
-- #endregion contracts

-- #region check
/-- A declared range's error (T12). -/
def limitErrors (t : TypeDecl) : List Error :=
  if limitsOK t then [] else
    let at_ := (t.limits.map (·.1)).getD t.name
    [{ id := .T12, position := at_.position, found := .text at_.text,
       message := match t.body with
         | .list .. => s!"`{t.name.text}` needs a nonempty range of nonnegative list lengths that fit `long`"
         | _ => s!"`{t.name.text}`'s range must be on a type stored as `int` or `long`, ascending, and fit its storage",
       fix := match t.body with
         | .list item _ => s!"type {t.name.text}: list<{item.text}> in 0..<8"
         | _ => s!"type {t.name.text}: int in 0..<60" }]

/-- Each `+` or `-` declared for a type with a range (O2). -/
def rangedOpErrors (file : File) (t : TypeDecl) : List Error :=
  if rangedOpsOK file t then [] else
    let found := file.ops.flatMap fun d =>
      if d.type.text != t.name.text then [] else
        match d.form with
        | .short ops => (ops.filter leavesRange).map fun o =>
            ({ id := .O2, position := o.position, found := .text o.op.symbol,
               message := s!"`{o.op.symbol}` could leave `{t.name.text}`'s range",
               fix := "compare values of a ranged type, `<`, `<=`, `>` or `>=`" } : Error)
        | .defined .. => []
    match found with
    | [] => [{ id := .O2, position := t.name.position, found := .text t.name.text,
               message := s!"an operation could leave `{t.name.text}`'s range",
               fix := "compare values of a ranged type, `<`, `<=`, `>` or `>=`" }]
    | errors => errors

/-- A type declaration's own errors: what it is stored as, then its name (T3), then,
when what it is stored as is valid, whether it can be written (T9), then its range (T12, O2). -/
def typeErrors (file : File) (writableNames : List String) (t : TypeDecl) : List Error :=
  let body := bodyErrors file t
  body ++ (typeNameError? t.name.text t.name.position).toList ++
    (if builtinNames.contains t.name.text then [{
      id := .M12
      message := s!"`{t.name.text}` is built in, so a type cannot take its name"
      position := t.name.position
      found := .text t.name.text
      fix := "a different name" }] else []) ++
    (if body.isEmpty && !writableNames.contains t.name.text then [{
      id := .T9
      message := s!"no value of `{t.name.text}` can be written: it always needs another"
      position := t.name.position
      found := .text t.name.text
      fix := "add a choice that ends it, such as `| end`" }] else []) ++
    limitErrors t ++ rangedOpErrors file t

/-- Function bodies accept match and if expressions. Other expression sites retain their original checks. -/
def fnErrorsInMode (file : File) (f : FnDecl) (matchFunctions : Bool) : List Error :=
  if matchFunctions then (fnErrors file f).filter (fun e => e.id != .MA0 && e.id != .IF0 && e.id != .R0 && e.id != .FO0 && e.id != .O10 && e.id != .W5 && e.id != .L9) else fnErrors file f

private def mapTypeErrors (file : File) (t : TypeDecl) : List Error :=
  match t.mapItems with
  | none => []
  | some (key, _) =>
    if file.setItemOK key.text then [] else [{
      id := .L11, position := key.position, found := .text key.text,
      message := "a map needs a named string or integer key type",
      fix := "use a key type stored as string, int, or long" }]

private def setTypeErrors (file : File) (t : TypeDecl) : List Error :=
  if !t.isSet then [] else
    let itemOK := match t.body with
      | .list item _ => file.setItemOK item.text
      | _ => false
    (if itemOK then [] else [{
      id := .L11, position := t.name.position, found := .text t.name.text,
      message := "a set needs a named string or integer item type",
      fix := "use an item type stored as string, int, or long" }]) ++
    (if (file.declaredOps.contains (t.name.text, .first)) then [{
      id := .L11, position := t.name.position, found := .text "first",
      message := "a set has no first member", fix := "remove the first operator grant" }] else [])

 /-- The errors in declarations, given the type, value, function and contract names
declared before them. The match lowering pass covers function bodies. -/
def checkDecls (file : File) (writableNames : List String) :
    List (String × Position) → List (String × Position) → List (String × Position) →
      List (String × Position) → List Decl → (matchFunctions : Bool := false) → List Error
  | _, _, _, _, [], _ => []
  | types, values, fns, contracts, .type t :: decls, matchFunctions =>
    typeErrors file writableNames t ++ repeatError .T4 "declaration" types t.name ++
      checkDecls file writableNames (addSeen types t.name) values fns contracts decls matchFunctions
  | types, values, fns, contracts, .platform p :: decls, matchFunctions =>
    walk (·.name) (typeErrors file writableNames) .T4 "declaration" types (p.types.map (·.2)) ++
      contractErrors file p.contract ++ repeatError .C1 "platform" contracts p.name ++
      platformEmptyErrors p ++
      checkDecls file writableNames (seenAfter (·.name) types (p.types.map (·.2))) values fns
        (addSeen contracts p.name) decls matchFunctions
  | types, values, fns, contracts, .value v :: decls, matchFunctions =>
    valueErrors file v ++ repeatError .V2 "declaration" values v.name ++
      checkDecls file writableNames types (addSeen values v.name) fns contracts decls matchFunctions
  | types, values, fns, contracts, .op d :: decls, matchFunctions =>
    opErrors file d ++ checkDecls file writableNames types values fns contracts decls matchFunctions
  | types, values, fns, contracts, .fn f :: decls, matchFunctions =>
    fnErrorsInMode file f matchFunctions ++
      if f.name.text == "main" then checkDecls file writableNames types values fns contracts decls matchFunctions
      else repeatError .F7 "function" fns f.name ++
        checkDecls file writableNames types values (addSeen fns f.name) contracts decls matchFunctions
  | types, values, fns, contracts, .test _ :: decls, matchFunctions =>
    checkDecls file writableNames types values fns contracts decls matchFunctions

-- #region unused
/-- The errors for what one declaration declares and nothing uses, given what the
file uses: a type, then its choices, then its parts (U1–U3); a value (U4); an
`op` line's operations, then its parameters (U5, U7); the values `main` declares
(U6); a contract, then its operations (U8, U9). -/
def declUnused (file : File) (uses : List Use) : Decl → List Error
  | .type t =>
    (if uses.contains (.type t.name.text) then []
      else [unusedError .U1 s!"type `{t.name.text}` is never used" t.name]) ++
    (t.choiceDecls.filter fun c => !uses.contains (.choice t.name.text c.tag.text)).map
      (fun c => unusedError .U2 s!"choice `{c.tag.text}` of `{t.name.text}` has no source" c.tag
        "construct a value with this tag, or remove the choice") ++
    (t.partDecls.filter fun tp => !uses.contains (.part t.name.text tp.1 tp.2.name.text)).map
      (fun tp => unusedError .U3 s!"part `{tp.2.name.text}` of `{t.name.text}` is never read" tp.2.name)
  | .platform p =>
    (if p.ops.isEmpty || uses.contains (.contract p.name.text) then []
      else [unusedError .U8 s!"platform `{p.name.text}` is never needed" p.name]) ++
    (p.ops.filter fun o => !uses.contains (.contractOp p.name.text o.name.text)).map
      (fun o => unusedError .U9 s!"operation `{o.name.text}` of `{p.name.text}` is never called" o.name) ++
    p.types.flatMap fun (d, t) =>
      (if uses.contains (.type t.name.text) then []
        else [unusedError .U1 s!"type `{t.name.text}` is never used" t.name]) ++
      (t.choiceDecls.filter fun c => d == .out && !uses.contains (.choice t.name.text c.tag.text)).map
        (fun c => unusedError .U2 s!"choice `{c.tag.text}` of `{t.name.text}` has no source" c.tag
          "construct a value with this tag, or remove the choice") ++
      (t.partDecls.filter fun tp => d == .in && !uses.contains (.part t.name.text tp.1 tp.2.name.text)).map
        (fun tp => unusedError .U3 s!"part `{tp.2.name.text}` of `{t.name.text}` is never read" tp.2.name)
  | .value v =>
    if uses.contains (.value v.name.text) then []
    else [unusedError .U4 s!"value `{v.name.text}` is never used" v.name]
  | .op d =>
    (d.symbols.filter fun o => !uses.contains (.op d.type.text o.op)).map (fun o => {
      id := .U5
      message := s!"operation `{o.op.symbol}` of `{d.type.text}` is never used"
      position := o.position
      found := .text o.op.symbol
      fix := "use it, or remove it" }) ++
    (d.params.filter fun p => p.text != "_" && !(d.bodyUses file).contains (.inScope p.text)).map
      (fun p => unusedError .U7 s!"parameter `{p.text}` is never used" p "rename it to `_`")
  | .fn f =>
    (if f.entry || uses.contains (.fn f.name.text) then []
      else [unusedError .U10 s!"function `{f.name.text}` is never called" f.name]) ++
    (f.params.filter fun p => !(f.bodyUses file).contains (.inScope p.name.text)).map
      (fun p => unusedError .U11 s!"parameter `{p.name.text}` is never used" p.name "remove it") ++
    (f.locals.filter fun n => !(f.bodyUses file).contains (.inScope n.text)).map
      (fun n => unusedError .U6 s!"`{n.text}` is never used" n)
  | .test t =>
    (t.locals.filter fun n => !(t.bodyUses file).contains (.inScope n.text)).map
      (fun n => unusedError .U6 s!"`{n.text}` is never used" n)

/-- The errors for everything nothing uses, declaration by declaration (U1–U9). -/
def unusedErrors (file : File) : List Error :=
  file.decls.flatMap (declUnused file file.uses) ++
    if file.fns.any (·.entry) then [] else [{
      id := .U13
      message := "the program has no entry point, so nothing in it is used"
      position := file.endsAt
      found := .endOfFile
      fix := "mark a function the platform calls `entry`: `entry fn main(): ExitCode`" }]
-- #endregion unused

/-- An error about a type that should be declared, told as B3 or B4 when the type is
`any` or `unit`, which belong only to a contract's operations (notebook:
reference/contracts): T1, T10, V4, M3, O1, C4 and C5 name the type they refuse. -/
def boundary (e : Error) : Error :=
  let refusesType := match e.id with
    | .T1 | .T10 | .V4 | .M3 | .O1 | .C4 | .C5 | .F3 => true
    | _ => false
  match e.found with
  | .text "any" =>
    if refusesType then { e with
      id := .B3
      message := "`any` is only the type of a contract operation's parameter"
      fix := "a declared type" } else e
  | .text "unit" =>
    if refusesType then { e with
      id := .B4
      message := "`unit` is only what a contract operation returns"
      fix := "a declared type" } else e
  | _ => e

/-- The errors in a file: declaration by declaration, in the order they are written,
then each operation a type declares twice (O3), then each loop (O8), then a second
`main` (M2), then what nothing uses (U1–U9). An error refusing `any` or `unit`
where a declared type belongs is B3 or B4. None means it is accepted. -/
def check (file : File) (matchFunctions : Bool := true) : List Error :=
  (checkDecls file (writable file) [] [] [] [] file.decls matchFunctions ++ opRepeats [] file.opSyms ++
    loopErrors file ++ mainRepeats file ++ testsErrors file ++ unusedErrors file).map boundary ++
  (if matchFunctions then (file.types.flatMap (fun t => setTypeErrors file t ++ mapTypeErrors file t) ++ conversionCheckErrors file).map boundary else [])
-- #endregion check

-- #region check-correct
/-- `Char.isUpper` is the specification's uppercase ASCII letter. -/
theorem isUpper_iff (c : Char) : c.isUpper = true ↔ IsAsciiUpper c := by
  simp [Char.isUpper, IsAsciiUpper, Char.le_def]

/-- `Char.isLower` is the specification's lowercase ASCII letter. -/
theorem isLower_iff (c : Char) : c.isLower = true ↔ IsAsciiLower c := by
  simp [Char.isLower, IsAsciiLower, Char.le_def]

/-- `Char.isAlphanum` is the specification's ASCII letter or digit. -/
theorem isAlphanum_iff (c : Char) : c.isAlphanum = true ↔ IsAsciiLetterOrDigit c := by
  simp [Char.isAlphanum, Char.isAlpha, Char.isUpper, Char.isLower, Char.isDigit,
    IsAsciiLetterOrDigit, Char.le_def, or_assoc]

/-- The checker finds no T3 error in a name exactly when the name is valid. -/
theorem typeNameError?_eq_none_iff (name : String) (position : Position) :
    typeNameError? name position = none ↔ ValidTypeName name := by
  unfold typeNameError? ValidTypeName
  split
  · rename_i h; simp [h]
  · rename_i first rest h
    simp only [h, List.cons.injEq]
    by_cases hu : first.isUpper = true
    · have hv : IsAsciiUpper first := (isUpper_iff first).mp hu
      simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i c hc
        simp only [reduceCtorEq, false_iff]
        rintro ⟨_, _, ⟨rfl, rfl⟩, _, hall⟩
        have hbad := List.find?_some hc
        have := (isAlphanum_iff c).mpr (hall c (List.mem_of_find?_eq_some hc))
        simp [this] at hbad
      · rename_i hn
        simp only [true_iff]
        refine ⟨first, rest, ⟨rfl, rfl⟩, hv, fun c hc => ?_⟩
        have := List.find?_eq_none.mp hn c hc
        exact (isAlphanum_iff c).mp (by simpa using this)
    · have hv : ¬ IsAsciiUpper first := fun h' => hu ((isUpper_iff first).mpr h')
      simp only [hu, Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨_, _, ⟨rfl, rfl⟩, h', _⟩
      exact hv h'

/-- The checker finds no V1, T6 or T7 error in a name exactly when the name is
valid. -/
theorem lowerNameError?_eq_none_iff (id : ErrorId) (what name : String) (position : Position) :
    lowerNameError? id what name position = none ↔ ValidLowerName name := by
  unfold lowerNameError? ValidLowerName
  split
  · rename_i h; simp [h]
  · rename_i first rest h
    simp only [h, List.cons.injEq]
    by_cases hu : first.isLower = true
    · have hv : IsAsciiLower first := (isLower_iff first).mp hu
      simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i c hc
        simp only [reduceCtorEq, false_iff]
        rintro ⟨_, _, ⟨rfl, rfl⟩, _, hall⟩
        have hbad := List.find?_some hc
        have := (isAlphanum_iff c).mpr (hall c (List.mem_of_find?_eq_some hc))
        simp [this] at hbad
      · rename_i hn
        simp only [true_iff]
        refine ⟨first, rest, ⟨rfl, rfl⟩, hv, fun c hc => ?_⟩
        have := List.find?_eq_none.mp hn c hc
        exact (isAlphanum_iff c).mp (by simpa using this)
    · have hv : ¬ IsAsciiLower first := fun h' => hu ((isLower_iff first).mpr h')
      simp only [hu, Bool.not_false, ↓reduceIte, reduceCtorEq, false_iff]
      rintro ⟨_, _, ⟨rfl, rfl⟩, h', _⟩
      exact hv h'

/-- `isNumeral` is the specification's number literal. -/
theorem isNumeral_iff (text : String) : isNumeral text = true ↔ IsNumeral text := by
  have hd : ∀ l : List Char, l.all isDigit = true ↔ ∀ c ∈ l, IsDigit c := by
    intro l; simp [isDigit, IsDigit, List.all_eq_true]
  unfold isNumeral IsNumeral
  cases h : text.toList with
  | nil => simp
  | cons c cs =>
    by_cases hc : c = '-'
    · subst hc
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, hd,
        List.cons.injEq, true_and]
      constructor
      · rintro ⟨hne, hall⟩; exact Or.inr ⟨cs, rfl, hne, hall⟩
      · rintro (⟨_, hall⟩ | ⟨ds, rfl, hne, hall⟩)
        · exact absurd (hall '-' (by simp)) (by simp [IsDigit])
        · exact ⟨hne, hall⟩
    · have : (match c :: cs with
          | '-' :: digits => !digits.isEmpty && digits.all isDigit
          | digits => !digits.isEmpty && digits.all isDigit) =
          (!(c :: cs).isEmpty && (c :: cs).all isDigit) := by
        split
        · rename_i h'; simp at h'; exact absurd h'.1 hc
        · rfl
      rw [this]
      simp only [Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, hd,
        List.cons.injEq, hc, false_and, exists_false, or_false]

/-- `isPrimitive` is the specification's primitive: `int` or `string`. -/
theorem isPrimitive_iff (word : String) : isPrimitive word = true ↔ IsPrimitive word := by
  unfold isPrimitive IsPrimitive Primitive.ofName?
  split <;> simp_all

/-- No repeated-name error exactly when no earlier name is this one. -/
theorem repeatError_eq_nil_iff (id : ErrorId) (what : String) (seen : List (String × Position))
    (name : Name) : repeatError id what seen name = [] ↔ ∀ x ∈ seen, x.1 ≠ name.text := by
  unfold repeatError
  cases h : seen.find? (·.1 == name.text) with
  | none =>
    simp only [true_iff]
    intro x hx heq
    have := List.find?_eq_none.mp h x hx
    simp [heq] at this
  | some y =>
    have hy := List.find?_some h
    have hm := List.mem_of_find?_eq_some h
    simp only [reduceCtorEq, false_iff]
    intro hall
    exact hall y hm (by simpa using hy)

/-- A walk finds no error exactly when no item has an error of its own, no two items
share a name, and none has a name already seen. -/
theorem walk_eq_nil_iff {α : Type} (key : α → Name) (own : α → List Error) (id : ErrorId)
    (what : String) : ∀ (seen : List (String × Position)) (as : List α),
    walk key own id what seen as = [] ↔
      (∀ a ∈ as, own a = []) ∧ (as.map (key · |>.text)).Nodup ∧
        ∀ a ∈ as, ∀ x ∈ seen, x.1 ≠ (key a).text
  | seen, [] => by simp [walk]
  | seen, a :: as => by
    simp only [walk, List.append_eq_nil_iff, repeatError_eq_nil_iff,
      walk_eq_nil_iff key own id what _ as]
    by_cases hs : seen.any (·.1 == (key a).text) = true
    · simp only [addSeen, hs, ↓reduceIte]
      obtain ⟨x, hx, hxd⟩ := List.any_eq_true.mp hs
      have hxd : x.1 = (key a).text := by simpa using hxd
      constructor
      · rintro ⟨⟨_, hdup⟩, _⟩; exact absurd hxd (hdup x hx)
      · rintro ⟨_, _, hseen⟩; exact absurd hxd (hseen a (by simp) x hx)
    · simp only [addSeen, hs, Bool.false_eq_true, ↓reduceIte]
      simp only [List.mem_append, List.mem_singleton, List.forall_mem_cons, List.map_cons,
        List.nodup_cons, List.mem_map]
      constructor
      · rintro ⟨⟨hv, hdup⟩, hvs, hnd, hseen⟩
        refine ⟨⟨hv, hvs⟩, ⟨?_, hnd⟩, hdup, fun e he x hx => hseen e he x (Or.inl hx)⟩
        rintro ⟨e, he, heq⟩
        exact hseen e he ((key a).text, (key a).position) (Or.inr rfl) heq.symm
      · rintro ⟨⟨hv, hvs⟩, ⟨hnot, hnd⟩, hdup, hseen⟩
        refine ⟨⟨hv, hdup⟩, hvs, hnd, fun e he x hx => ?_⟩
        rcases hx with hx | rfl
        · exact hseen e he x hx
        · intro heq; exact hnot ⟨e, he, heq.symm⟩

/-- `isDeclared` is a type of that name being declared. -/
theorem isDeclared_iff (file : File) (word : String) :
    isDeclared file word = true ↔ (file.typeNamed? word).isSome := by
  simp [isDeclared]

/-- The checker finds no error in a part exactly when it is valid. -/
theorem partErrors_eq_nil_iff (file : File) (part : PartDecl) :
    partErrors file part = [] ↔ ValidPart file part := by
  unfold partErrors ValidPart
  rw [List.append_eq_nil_iff, Option.toList_eq_nil_iff, lowerNameError?_eq_none_iff,
    ← isPrimitive_iff, ← isDeclared_iff]
  cases isPrimitive part.type.text <;> cases isDeclared file part.type.text <;> simp

/-- The checker finds no error in parts exactly when they are valid. -/
theorem partsErrors_eq_nil_iff (file : File) (parts : List PartDecl) :
    partsErrors file parts = [] ↔ ValidParts file parts := by
  unfold partsErrors ValidParts
  rw [walk_eq_nil_iff]
  simp [partErrors_eq_nil_iff]

/-- The checker finds no error in a choice exactly when its tag and parts are valid. -/
theorem choiceErrors_eq_nil_iff (file : File) (choice : ChoiceDecl) :
    choiceErrors file choice = [] ↔ ValidLowerName choice.tag.text ∧ ValidParts file choice.parts := by
  unfold choiceErrors
  rw [List.append_eq_nil_iff, Option.toList_eq_nil_iff, lowerNameError?_eq_none_iff,
    partsErrors_eq_nil_iff]

/-- The checker finds no error in what a type is stored as exactly when it is valid. -/
theorem bodyErrors_eq_nil_iff (file : File) (t : TypeDecl) :
    bodyErrors file t = [] ↔ ValidBody file t.body := by
  unfold bodyErrors
  cases t.body with
  | stored r =>
    simp only [ValidBody, ← isPrimitive_iff]
    cases isPrimitive r.text <;> simp
  | parts ps => simp only [ValidBody, partsErrors_eq_nil_iff]
  | choices cs =>
    simp only [ValidBody, List.append_eq_nil_iff, walk_eq_nil_iff, choiceErrors_eq_nil_iff]
    by_cases hlen : cs.length < 2
    · simp only [hlen, ↓reduceIte, reduceCtorEq, false_and, false_iff]
      omega
    · simp only [hlen, ↓reduceIte, true_and]
      constructor
      · rintro ⟨hown, hnd, _⟩; exact ⟨by omega, hnd, hown⟩
      · rintro ⟨_, hnd, hown⟩; exact ⟨hown, hnd, by simp⟩
  | range item =>
    simp only [ValidBody]
    cases rangeItemOK file item.text <;> simp
  | list item _ =>
    simp only [ValidBody]
    by_cases hp : isPrimitive item.text = true
    · simp [hp, (isPrimitive_iff _).mp hp]
    · have hnp : ¬ IsPrimitive item.text := fun h => hp ((isPrimitive_iff _).mpr h)
      by_cases hd : isDeclared file item.text = true
      · simp [hp, hd, hnp, (isDeclared_iff _ _).mp hd]
      · have hs : ¬ (file.typeNamed? item.text).isSome := fun h => hd ((isDeclared_iff _ _).mpr h)
        simp [hp, hd, hs]

/-- A type found by name is one of the file's types, with that name. -/
theorem typeNamed?_mem {file : File} {name : String} {t : TypeDecl}
    (h : file.typeNamed? name = some t) : t ∈ file.allTypes ∧ t.name.text = name := by
  unfold File.typeNamed? at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- What `canWrite` finds writable is writable, when all it is given is. -/
theorem canWrite_sound (file : File) (known : List String)
    (hknown : ∀ m ∈ known, Writable file m) (name : String)
    (h : canWrite file known name = true) : Writable file name := by
  unfold canWrite at h
  cases hn : file.typeNamed? name with
  | none => simp [hn] at h
  | some t =>
    simp only [hn] at h
    cases hb : t.body with
    | stored r => exact .stored hn hb
    | range _ => exact .range hn hb
    | parts ps =>
      simp only [hb, List.all_eq_true, List.contains_iff_mem] at h
      exact .parts hn hb (fun part hp => hknown _ (h part hp))
    | choices cs =>
      simp only [hb, List.any_eq_true, List.all_eq_true, List.contains_iff_mem] at h
      obtain ⟨choice, hc, hall⟩ := h
      exact .choice hn hb hc (fun part hp => hknown _ (hall part hp))
    | list item ne =>
      simp only [hb, Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at h
      refine .list hn hb (fun hne => ?_)
      rcases h with h | h
      · rw [hne] at h; cases h
      · exact hknown _ h

/-- Everything `writableFrom` finds is writable, when all it starts from is. -/
theorem writableFrom_sound (file : File) : ∀ (known : List String),
    (∀ m ∈ known, Writable file m) → ∀ n ∈ writableFrom file known, Writable file n := by
  intro known
  induction known using writableFrom.induct file with
  | case1 known added hadded =>
    intro hknown
    rw [writableFrom]; refine (ite_eq_left hadded).symm ▸ ?_
    exact hknown
  | case2 known added hne ih =>
    intro hknown
    rw [writableFrom]; refine (ite_eq_right hne).symm ▸ ?_
    apply ih
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hknown m hm
    · simp only [added, List.mem_filter, Bool.and_eq_true] at hm
      exact canWrite_sound file known hknown m hm.2.2

/-- What `writableFrom` gives contains what it starts from, and adds nothing more:
every type it leaves out cannot be written given it. -/
theorem writableFrom_closed (file : File) : ∀ (known : List String),
    (∀ m ∈ known, m ∈ writableFrom file known) ∧
      ∀ n ∈ file.allTypes.map (·.name.text), n ∉ writableFrom file known →
        canWrite file (writableFrom file known) n = false := by
  intro known
  induction known using writableFrom.induct file with
  | case1 known added hadded =>
    rw [writableFrom]; refine (ite_eq_left hadded).symm ▸ ?_
    refine ⟨fun m hm => hm, fun n hn hout => ?_⟩
    cases hc : canWrite file known n
    · rfl
    · have : n ∈ added := by
        simp only [added, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨hn, by simpa using hout, hc⟩
      rw [hadded] at this
      simp at this
  | case2 known added hne ih =>
    rw [writableFrom]; refine (ite_eq_right hne).symm ▸ ?_
    exact ⟨fun m hm => ih.1 m (List.mem_append_left _ hm), ih.2⟩

/-- A name is found writable exactly when its type is writable (T9). -/
theorem mem_writable_iff (file : File) (name : String) :
    name ∈ writable file ↔ Writable file name := by
  unfold writable
  constructor
  · exact writableFrom_sound file [] (by simp) name
  · intro h
    induction h with
    | @stored name t r hn hb =>
      refine Classical.byContradiction fun hout => ?_
      have hc := (writableFrom_closed file []).2 name
        (List.mem_map.mpr ⟨t, (typeNamed?_mem hn).1, (typeNamed?_mem hn).2⟩) hout
      simp [canWrite, hn, hb] at hc
    | @range name t item hn hb =>
      refine Classical.byContradiction fun hout => ?_
      have hc := (writableFrom_closed file []).2 name
        (List.mem_map.mpr ⟨t, (typeNamed?_mem hn).1, (typeNamed?_mem hn).2⟩) hout
      simp [canWrite, hn, hb] at hc
    | @parts name t ps hn hb _ ih =>
      refine Classical.byContradiction fun hout => ?_
      have hc := (writableFrom_closed file []).2 name
        (List.mem_map.mpr ⟨t, (typeNamed?_mem hn).1, (typeNamed?_mem hn).2⟩) hout
      simp only [canWrite, hn, hb, List.all_eq_false, List.contains_iff_mem] at hc
      obtain ⟨part, hp, hnot⟩ := hc
      exact absurd (ih part hp) (by simpa using hnot)
    | @choice name t cs c hn hb hc' _ ih =>
      refine Classical.byContradiction fun hout => ?_
      have hc := (writableFrom_closed file []).2 name
        (List.mem_map.mpr ⟨t, (typeNamed?_mem hn).1, (typeNamed?_mem hn).2⟩) hout
      simp only [canWrite, hn, hb, List.any_eq_false, List.all_eq_true,
        List.contains_iff_mem] at hc
      exact hc c hc' (fun part hp => by simpa using ih part hp)
    | @list name t item ne hn hb _ ih =>
      refine Classical.byContradiction fun hout => ?_
      have hc := (writableFrom_closed file []).2 name
        (List.mem_map.mpr ⟨t, (typeNamed?_mem hn).1, (typeNamed?_mem hn).2⟩) hout
      simp only [canWrite, hn, hb, Bool.or_eq_false_iff, Bool.not_eq_eq_eq_not, Bool.not_false,
        List.contains_iff_mem] at hc
      obtain ⟨hne, hnot⟩ := hc
      have := ih hne
      simp_all

/-- Following parts gives no error exactly when it reaches the type expected. -/
theorem followErrors_eq_nil_iff (file : File) (head : Name) (whole : List Name)
    (expected : String) : ∀ (type : String) (parts : List Name),
    followErrors file head whole expected type parts = [] ↔
      followParts file type parts = some expected
  | type, [] => by
    simp only [followErrors, followParts, Option.some.injEq]
    by_cases h : type = expected <;> simp [h]
  | type, part :: parts => by
    simp only [followErrors, followParts]
    cases ht : file.typeNamed? type with
    | none => simp
    | some t =>
      obtain ⟨tn, body⟩ := t
      cases body with
      | parts ps =>
        simp only
        cases hp : ps.find? (·.name.text == part.text) with
        | none => simp
        | some p => exact followErrors_eq_nil_iff file head whole expected p.type.text parts
      | stored _ => simp
      | choices _ => simp
      | range item =>
        simp only
        split
        · exact followErrors_eq_nil_iff file head whole expected item.text parts
        · simp
      | list item _ =>
        simp only
        by_cases hf : part.text = "first"
        · by_cases hd : file.declaredOps.contains (type, .first) = true
          · simp only [hf, hd, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            exact followErrors_eq_nil_iff file head whole expected item.text parts
          · have hd' : (type, Op.first) ∉ file.declaredOps := by simpa using hd
            simp [hf, hd', File.countPartResult?]
        · have hfb : (part.text == "first") = false := by simpa using hf
          simp only [hfb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          split <;> rename_i selected
          · simp only [selected]
            exact followErrors_eq_nil_iff file head whole expected _ parts
          · simp [selected]

/-- The scoped lookup and diagnostics agree about the type of a path. -/
theorem followScopedErrors_eq_nil_iff (file : File) (scope : ValueScope) (head : Name)
    (parts : List Name) (expected type : String)
    (known : nameType file scope.values head.text = some type) :
    followScopedErrors file scope head parts expected type = [] ↔
      scope.follow file head parts = some expected := by
  cases parts with
  | nil => simpa [followScopedErrors, ValueScope.follow, known] using
      followErrors_eq_nil_iff file head [] expected type []
  | cons part rest =>
    cases active : scope.choices.lookup head.text with
    | none => simpa [followScopedErrors, ValueScope.follow, active, known] using
        followErrors_eq_nil_iff file head (part :: rest) expected type (part :: rest)
    | some choice =>
      cases field : choice.parts.find? (·.name.text == part.text) with
      | none => simp [followScopedErrors, ValueScope.follow, active, field]
      | some declaration => simpa [followScopedErrors, ValueScope.follow, active, field] using
          followErrors_eq_nil_iff file head (part :: rest) expected declaration.type.text rest

/-- `declares` is the specification's `Declares`. -/
theorem declares_iff (file : File) (type : String) (op : Op) :
    declares file type op = true ↔ Declares file type op := by
  simp [declares, Declares]

-- The checker finds no error in a value exactly when it fits its type (V3, V5, O4,
-- O6, O7, O9).
mutual
theorem fitErrors_eq_nil_iff (file : File) (test : Bool) (env : List (String × String)) {needs : List String} : ∀ (v : Value)
    (name : String), fitErrors file test env needs v name = [] ↔ Fits file test env v name
  | .number text position, name => by
    unfold fitErrors
    rw [List.append_eq_nil_iff, madeInErrors_eq_nil_iff]
    cases hn : file.typeNamed? name with
    | none =>
      simp only [reduceCtorEq, and_false, false_iff]
      intro hf; cases hf; simp_all
    | some t =>
      obtain ⟨tn, body, limits, unordered, mapItems⟩ := t
      cases body with
      | stored r =>
        simp only
        constructor
        · rintro ⟨hd, h⟩
          split at h
          · rename_i hc
            split at h
            · rename_i ha
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              obtain ⟨⟨⟨hp, hnum⟩, hlo⟩, hhi⟩ := hc
              exact .number hn rfl (by simpa using hp) ((isNumeral_iff _).mp hnum) hlo hhi ha hd
            · simp at h
          · simp at h
        · intro hf
          cases hf with
          | number hn' hb hp hnum hlo hhi ha hd =>
            rw [hn] at hn'; cases hn'; cases hb
            refine ⟨hd, ?_⟩
            have hc : ((r.text == "int" || r.text == "long") && isNumeral text &&
                decide (integerMin r.text ≤ text.toInt!) && decide (text.toInt! ≤ integerMax r.text)) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq]
              exact ⟨⟨⟨by simpa using hp, (isNumeral_iff _).mpr hnum⟩, hlo⟩, hhi⟩
            simp only [hc, ha, ↓reduceIte]
      | parts ps =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
      | choices cs =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
      | list item ne | range item =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
  | .decimal _ position, name => by
    unfold fitErrors
    rw [List.append_eq_nil_iff, madeInErrors_eq_nil_iff]
    cases hn : file.typeNamed? name with
    | none =>
      simp only [reduceCtorEq, and_false, false_iff]
      intro hf; cases hf; simp_all
    | some t =>
      obtain ⟨tn, body⟩ := t
      cases body with
      | stored r =>
        simp only
        constructor
        · rintro ⟨hd, h⟩
          split at h
          · rename_i hc
            exact .decimal hn rfl (by simpa using hc) hd
          · simp at h
        · intro hf
          cases hf with
          | decimal hn' hb hs hd =>
            rw [hn] at hn'; cases hn'; cases hb
            exact ⟨hd, by simp [hs]⟩
      | parts ps =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
      | choices cs =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
      | list item ne | range item =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
  | .text _ position, name => by
    unfold fitErrors
    rw [List.append_eq_nil_iff, madeInErrors_eq_nil_iff]
    cases hn : file.typeNamed? name with
    | none =>
      simp only [reduceCtorEq, and_false, false_iff]
      intro hf; cases hf; simp_all
    | some t =>
      obtain ⟨tn, body⟩ := t
      cases body with
      | stored r =>
        simp only
        constructor
        · rintro ⟨hd, h⟩
          split at h
          · rename_i hc
            exact .text hn rfl (by simpa using hc) hd
          · simp at h
        · intro hf
          cases hf with
          | text hn' hb hs hd =>
            rw [hn] at hn'; cases hn'; cases hb
            exact ⟨hd, by simp [hs]⟩
      | parts ps =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
      | choices cs =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
      | list item ne | range item =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
  | .parts fields position, name => by
    unfold fitErrors
    rw [List.append_eq_nil_iff, madeInErrors_eq_nil_iff]
    cases hn : file.typeNamed? name with
    | none =>
      simp only [reduceCtorEq, and_false, false_iff]
      intro hf; cases hf; simp_all
    | some t =>
      obtain ⟨tn, body⟩ := t
      cases body with
      | parts ps =>
        simp only
        rw [fieldsErrors_eq_nil_iff file test env fields ps position]
        constructor
        · rintro ⟨hd, h⟩; exact .parts hn rfl hd h
        · intro hf
          cases hf with
          | parts hn' hb hd hfp => rw [hn] at hn'; cases hn'; cases hb; exact ⟨hd, hfp⟩
      | stored r =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
      | choices cs =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
      | list item ne | range item =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
  | .tag tag fields, name => by
    simp only [fitErrors, List.append_eq_nil_iff, madeInErrors_eq_nil_iff]
    cases hn : file.typeNamed? name with
    | none =>
      simp only [reduceCtorEq, and_false, false_iff]
      intro hf; cases hf; simp_all
    | some t =>
      obtain ⟨tn, body⟩ := t
      cases body with
      | choices cs =>
        simp only
        cases hc : cs.find? (·.tag.text == tag.text) with
        | none =>
          simp only [reduceCtorEq, and_false, false_iff]
          intro hf
          cases hf with
          | tag hn' hb hc' _ _ => rw [hn] at hn'; cases hn'; cases hb; simp_all
        | some choice =>
          simp only
          rw [fieldsErrors_eq_nil_iff file test env fields choice.parts tag.position]
          constructor
          · rintro ⟨allowed, read⟩; exact .tag hn rfl hc allowed read
          · intro hf
            cases hf with
            | tag hn' hb hc' allowed hfp =>
              rw [hn] at hn'; cases hn'; cases hb; rw [hc] at hc'; cases hc'; exact ⟨allowed, hfp⟩
      | stored r =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
      | parts ps =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
      | list item ne | range item =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
  | .path head parts, name => by
    have named : ∀ (h : parts = [] → choiceOf? file name head.text = none),
        (match nameType file env head.text with
          | some type => followErrors file head parts name type parts
          | none =>
            match file.typeNamed? name with
            | some { body := .choices _, .. } =>
              if parts.isEmpty then [{
                id := .V5
                message := s!"`{head.text}` is not a choice of `{name}`, or a declared value"
                position := head.position
                found := .text head.text
                fix := s!"one of the choices of `{name}`" }]
              else [{
                id := .O6
                message := s!"`{head.text}` is not a declared value"
                position := head.position
                found := .text head.text
                fix := s!"declare it, `let {head.text}: {name} = …`, or use a declared value" }]
            | _ => [{
                id := .O6
                message := s!"`{head.text}` is not a declared value"
                position := head.position
                found := .text head.text
                fix := s!"declare it, `let {head.text}: {name} = …`, or use a declared value" }]
          : List Error) = [] ↔ Fits file test env (.path head parts) name := by
      intro hnot
      cases ht : nameType file env head.text with
      | some type =>
        simp only
        rw [followErrors_eq_nil_iff]
        constructor
        · intro hf; exact .path hnot ht hf
        · intro hf
          cases hf with
          | tagAlone hc _ _ => rw [hnot rfl] at hc; cases hc
          | path _ ht' hf' => rw [ht] at ht'; cases ht'; exact hf'
      | none =>
        simp only
        constructor
        · intro h; split at h <;> (try split at h) <;> simp at h
        · intro hf
          cases hf with
          | tagAlone hc _ _ => rw [hnot rfl] at hc; cases hc
          | path _ ht' _ => rw [ht] at ht'; cases ht'
    unfold fitErrors
    cases parts with
    | nil =>
      simp only [List.isEmpty_nil, ↓reduceIte]
      cases hc : choiceOf? file name head.text with
      | some choice =>
        simp only
        cases hp : choice.parts with
        | nil =>
          simp only [List.append_nil, madeInErrors_eq_nil_iff]
          constructor
          · exact .tagAlone hc hp
          · intro h
            cases h with
            | tagAlone _ _ allowed => exact allowed
            | path hnot _ _ => rw [hnot rfl] at hc; cases hc
        | cons part _ =>
          simp only [List.append_eq_nil_iff, reduceCtorEq, and_false, false_iff]
          intro hf
          cases hf with
          | tagAlone hc' hp' _ => rw [hc] at hc'; cases hc'; rw [hp] at hp'; cases hp'
          | path hnot _ _ => rw [hnot rfl] at hc; cases hc
      | none => exact named (fun _ => hc)
    | cons p ps =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      exact named (fun h => by cases h)
  | .binary op left right, name => by
    unfold fitErrors
    rw [List.append_eq_nil_iff, List.append_eq_nil_iff, List.append_eq_nil_iff, fitErrors_eq_nil_iff file test env left,
      fitErrors_eq_nil_iff file test env right, divisionErrors_eq_nil]
    constructor
    · rintro ⟨⟨⟨hd, hl⟩, hr⟩, divide⟩
      have : (declares file name op.op && !(op.op.onList || op.op.isComparison)) = true := by
        cases h : (declares file name op.op && !(op.op.onList || op.op.isComparison))
        · simp at hd
          simp [hd.1, hd.2.1, hd.2.2] at h
        · rfl
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at this
      exact .binary ((declares_iff _ _ _).mp this.1) this.2 hl hr divide
    · intro hf
      cases hf with
      | binary hd hno hl hr divide => simp [(declares_iff _ _ _).mpr hd, hno, hl, hr, divide]
  | .call fn arguments, name => by
    unfold fitErrors
    cases hf : file.fnNamed? fn.text with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro h; cases h; simp_all
    | some f =>
      simp only
      by_cases he : f.entry = true
      · simp only [he, ↓reduceIte, reduceCtorEq, false_iff]
        intro h
        cases h with
        | call hf' he' _ _ => rw [hf] at hf'; cases hf'; simp_all
      · simp only [he, Bool.false_eq_true, ↓reduceIte]
        by_cases hr : f.result.text = name
        · simp only [hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            callArgsErrors_eq_nil_iff file test env fn arguments f.params]
          constructor
          · intro ha; exact .call hf (by simpa using he) hr ha
          · intro h
            cases h with
            | call hf' _ _ ha => rw [hf] at hf'; cases hf'; exact ha
        · have hb : (f.result.text != name) = true := by simpa using hr
          simp only [hb, ↓reduceIte, reduceCtorEq, false_iff]
          intro h
          cases h with
          | call hf' _ hr' _ => rw [hf] at hf'; cases hf'; exact hr hr'

  | .listAppend target item methodName receiver, name => by
    by_cases diff : receiver = name
    · subst name
      cases endpoint : file.listItem? receiver with
      | none =>
        simp [fitErrors, endpoint]
        intro fitted
        cases fitted with
        | listAppend found _ _ _ _ => rw [endpoint] at found; contradiction
      | some itemType =>
        by_cases capacity : file.unboundedLength receiver = true
        · simp only [fitErrors, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
            endpoint, capacity, List.nil_append, List.append_eq_nil_iff, madeInErrors_eq_nil_iff]
          rw [fitErrors_eq_nil_iff file test env target receiver, fitErrors_eq_nil_iff file test env item itemType]
          constructor
          · rintro ⟨⟨made, lhs⟩, rhs⟩
            exact .listAppend endpoint capacity lhs rhs made
          · intro fitted
            cases fitted with
            | listAppend found _ lhs rhs made =>
              rw [endpoint] at found; cases found
              exact ⟨⟨made, lhs⟩, rhs⟩
        · have denied : file.unboundedLength receiver = false := Bool.eq_false_iff.mpr capacity
          simp only [fitErrors, endpoint, denied, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
          split <;> simp
          all_goals intro fitted
          all_goals cases fitted with
          | listAppend _ allowed _ _ _ => simp [denied] at allowed
    · have different : (receiver != name) = true := by simpa using diff
      simp [fitErrors, different]
      intro fitted
      cases fitted
      contradiction

  | .method target fn arguments receiver, name => by
    unfold fitErrors
    rw [ValueScope.typeOf_empty]
    cases ht : Value.typeOf? file env target with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro h; cases h with
      | method ht' _ _ _ _ _ _ _ _ => rw [ht] at ht'; cases ht'
    | some t =>
      simp only
      by_cases htr : t = receiver
      · subst htr
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
        cases hf : file.fnNamed? (methodKey t fn.text) with
        | none =>
          simp only [reduceCtorEq, false_iff]
          intro h; cases h with
          | method _ hf' _ _ _ _ _ _ _ => rw [hf] at hf'; cases hf'
        | some f =>
          simp only
          by_cases hm : (!f.method || f.entry) = true
          · simp only [hm, ↓reduceIte, reduceCtorEq, false_iff]
            intro h; cases h with
            | method _ hf' hm' he' _ _ _ _ _ =>
              rw [hf] at hf'; cases hf'; rw [hm', he'] at hm; simp at hm
          · simp only [hm, Bool.false_eq_true, ↓reduceIte]
            have hm1 : f.method = true := by
              cases h1 : f.method <;> cases h2 : f.entry <;> simp_all
            have he1 : f.entry = false := by
              cases h1 : f.method <;> cases h2 : f.entry <;> simp_all
            by_cases hr : f.result.text = name
            · simp only [hr, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
              cases hp : f.params with
              | nil =>
                simp only [reduceCtorEq, false_iff]
                intro h; cases h with
                | method _ hf' _ _ _ hps _ _ _ => rw [hf] at hf'; cases hf'; rw [hp] at hps; cases hps
              | cons recv params =>
                simp only
                by_cases hrt : recv.type.text = t
                · simp only [hrt, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
                    List.append_eq_nil_iff, fitErrors_eq_nil_iff file test env target t,
                    callArgsErrors_eq_nil_iff file test env fn arguments params]
                  constructor
                  · rintro ⟨h1, h2⟩; exact .method ht hf hm1 he1 hr hp hrt h1 h2
                  · intro h; cases h with
                    | method _ hf' _ _ _ hps _ h1 h2 =>
                      rw [hf] at hf'; cases hf'; rw [hp] at hps; cases hps; exact ⟨h1, h2⟩
                · have hb : (recv.type.text != t) = true := by simpa using hrt
                  simp only [hb, ↓reduceIte, reduceCtorEq, false_iff]
                  intro h; cases h with
                  | method _ hf' _ _ _ hps hrt' _ _ =>
                    rw [hf] at hf'; cases hf'; rw [hp] at hps; cases hps; exact hrt hrt'
            · have hb : (f.result.text != name) = true := by simpa using hr
              simp only [hb, ↓reduceIte, reduceCtorEq, false_iff]
              intro h; cases h with
              | method _ hf' _ _ hr' _ _ _ _ => rw [hf] at hf'; cases hf'; exact hr hr'
      · have hb : (t != receiver) = true := by simpa using htr
        simp only [hb, ↓reduceIte, reduceCtorEq, false_iff]
        intro h; cases h with
        | method ht' _ _ _ _ _ _ _ _ => rw [ht] at ht'; cases ht'; exact htr rfl

  | .forValue .., _ => by
    simp only [fitErrors, List.append_eq_nil_iff, reduceCtorEq, and_false, false_iff]
    intro h
    cases h
  | .ifValue .., _ => by
    simp only [fitErrors]
    split <;> simp only [List.append_eq_nil_iff, reduceCtorEq, and_false, false_iff] <;>
      intro h <;> cases h
  | .convert .., _ => by
    simp only [fitErrors, List.append_eq_nil_iff, List.cons_ne_nil, and_false, false_iff]
    intro h
    cases h
  | .matchCall .., _ => by
    simp only [fitErrors]
    split
    · simp only [reduceCtorEq, false_iff]
      intro h
      cases h
    · split <;> simp only [reduceCtorEq, false_iff] <;> intro h <;> cases h
  | .matchValue _ (_ :: _) _ _, _ => by
    simp only [fitErrors, reduceCtorEq, false_iff]
    intro h
    cases h
  | .matchValue _ [] _ _, _ => by
    simp only [fitErrors]
    split <;> simp only [List.append_eq_nil_iff, reduceCtorEq, and_false, false_iff] <;>
      intro h <;> cases h
  | .range start upper position, name => by
    simp only [fitErrors, List.append_eq_nil_iff, madeInErrors_eq_nil_iff]
    cases item : file.rangeItem? name with
    | none =>
      simp only [reduceCtorEq, and_false, false_iff]
      intro valid
      cases valid with
      | range found _ _ _ _ => rw [item] at found; contradiction
    | some endpoint =>
      simp only [List.append_eq_nil_iff, fitErrors_eq_nil_iff file test env start endpoint,
        fitErrors_eq_nil_iff file test env upper endpoint]
      constructor
      · rintro ⟨made, ⟨first, last⟩, order⟩
        cases h : literalRangeOrder start upper with
        | none => simp [h] at order
        | some decision =>
          cases decision
          · simp [h] at order
          · exact .range item h first last made
      · intro h
        cases h with
        | range found order first last made =>
          rw [item] at found
          cases found
          exact ⟨made, ⟨first, last⟩, by simp [order]⟩
  | .list items position, name => by
    unfold fitErrors
    rw [List.append_eq_nil_iff, madeInErrors_eq_nil_iff]
    cases hn : file.typeNamed? name with
    | none =>
      simp only [reduceCtorEq, and_false, false_iff]
      intro hf; cases hf; simp_all
    | some t =>
      obtain ⟨tn, body, bounds, unordered, mapItems⟩ := t
      cases body with
      | list item ne =>
        simp only [List.append_eq_nil_iff, itemsErrors_eq_nil_iff file test env items item.text]
        constructor
        · rintro ⟨hd, ⟨⟨hne, length⟩, distinct⟩, hi⟩
          have allowed : (TypeDecl.mk tn (.list item ne) bounds unordered mapItems).admits items.length = true := by
            split at length <;> simp_all
          refine .list hn rfl (fun h he => ?_) allowed (by split at distinct <;> simp_all) hi hd
          subst he; simp [h] at hne
        · intro hf
          cases hf with
          | list hn' hb hne length distinct hi hd =>
            rw [hn] at hn'; cases hn'; cases hb
            refine ⟨hd, ⟨⟨?_, by simp [length]⟩, by simp [distinct]⟩, hi⟩
            cases ne
            · simp
            · cases items with
              | nil => exact absurd rfl (hne rfl)
              | cons _ _ => simp
      | stored r | range _ =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
      | parts ps =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all
      | choices cs =>
        simp only [reduceCtorEq, and_false, false_iff]
        intro hf; cases hf; simp_all

/-- The checker finds no error in a list's items exactly when each fits the item type. -/
theorem itemsErrors_eq_nil_iff (file : File) (test : Bool) (env : List (String × String)) {needs : List String} :
    ∀ (vs : List Value) (type : String), itemsErrors file test env needs vs type = [] ↔ FitsItems file test env vs type
  | [], _ => by simp [itemsErrors]; exact .nil
  | v :: vs, type => by
    unfold itemsErrors
    simp only [List.append_eq_nil_iff, fitErrors_eq_nil_iff file test env v,
      itemsErrors_eq_nil_iff file test env vs type]
    constructor
    · rintro ⟨h1, h2⟩; exact .cons h1 h2
    · intro h; cases h with | cons h1 h2 => exact ⟨h1, h2⟩

theorem fieldsErrors_eq_nil_iff (file : File) (test : Bool) (env : List (String × String)) {needs : List String} :
    ∀ (fields : List (Name × Value)) (parts : List PartDecl) (position : Position),
    fieldsErrors file test env needs fields parts position = [] ↔ FitsParts file test env fields parts
  | [], [], _ => by simp [fieldsErrors]; exact .nil
  | (given, value) :: fields, part :: parts, position => by
    unfold fieldsErrors
    by_cases hname : (given.text == part.name.text) = true
    · simp only [hname, ↓reduceIte, List.append_eq_nil_iff,
        fitErrors_eq_nil_iff file test env value, fieldsErrors_eq_nil_iff file test env fields parts position]
      constructor
      · rintro ⟨h1, h2⟩; exact .cons (by simpa using hname) h1 h2
      · intro hf; cases hf with | cons _ h1 h2 => exact ⟨h1, h2⟩
    · simp only [hname, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      intro hf; cases hf with | cons heq _ _ => simp_all
  | [], _ :: _, _ => by simp [fieldsErrors]; intro hf; cases hf
  | (_, _) :: _, [], _ => by simp [fieldsErrors]; intro hf; cases hf

theorem callArgsErrors_eq_nil_iff (file : File) (test : Bool) (env : List (String × String)) {needs : List String} (fn : Name) :
    ∀ (values : List Value) (params : List ParamDecl),
    callArgsErrors file test env needs fn values params = [] ↔ FitsArgs file test env values params
  | [], [] => by simp [callArgsErrors]; exact .nil
  | value :: values, param :: params => by
    unfold callArgsErrors
    simp only [List.append_eq_nil_iff, fitErrors_eq_nil_iff file test env value,
      callArgsErrors_eq_nil_iff file test env fn values params]
    constructor
    · rintro ⟨h1, h2⟩; exact .cons h1 h2
    · intro h; cases h with | cons h1 h2 => exact ⟨h1, h2⟩
  | [], _ :: _ => by simp [callArgsErrors]; intro h; cases h
  | _ :: _, [] => by simp [callArgsErrors]; intro h; cases h
end

/-- The checker finds no error in a value declaration exactly when it is valid. -/
theorem valueErrors_eq_nil_iff (file : File) (v : ValueDecl) :
    valueErrors file v = [] ↔ ValidValueDecl file v := by
  unfold valueErrors ValidValueDecl
  rw [List.append_eq_nil_iff, Option.toList_eq_nil_iff, lowerNameError?_eq_none_iff]
  by_cases hp : isPrimitive v.type.text = true
  · have := (isPrimitive_iff _).mp hp
    simp [hp, this]
  · have hnp : ¬ IsPrimitive v.type.text := fun h => hp ((isPrimitive_iff _).mpr h)
    simp only [hp, Bool.false_eq_true, ↓reduceIte]
    by_cases hd : isDeclared file v.type.text = true
    · have hs := (isDeclared_iff _ _).mp hd
      simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, fitErrors_eq_nil_iff]
      simp [hnp, hs, and_comm]
    · have hs : ¬ (file.typeNamed? v.type.text).isSome := fun h => hd ((isDeclared_iff _ _).mpr h)
      simp [hd, hs]

/-- The checker finds no error in a parameter's name exactly when it is valid. -/
theorem paramErrors_eq_nil_iff (param : Name) :
    paramErrors param = [] ↔ ValidParamName param.text := by
  unfold paramErrors ValidParamName
  by_cases h : param.text = "_"
  · simp [h]
  · simp only [beq_iff_eq, h, ↓reduceIte, false_or]
    rw [Option.toList_eq_nil_iff, lowerNameError?_eq_none_iff]

/-- The checker finds no `_` read exactly when the result reads none. -/
theorem underscoreErrors_eq_nil_iff (body : Value) :
    underscoreErrors body = [] ↔ ∀ head ∈ body.heads, head.text ≠ "_" := by
  simp [underscoreErrors, List.filter_eq_nil_iff]

/-- The checker finds no error in an `op` line exactly when it is valid. -/
theorem opErrors_eq_nil_iff (file : File) (d : OpDecl) :
    opErrors file d = [] ↔ ValidOpDecl file d := by
  unfold opErrors ValidOpDecl
  cases ht : file.typeNamed? d.type.text with
  | none => simp
  | some t =>
    obtain ⟨tn, body⟩ := t
    obtain ⟨dtype, form⟩ := d
    cases body <;> cases form
    case stored.short r ops =>
      by_cases hi : r.text = "int" <;> by_cases hl : r.text = "long" <;> by_cases hs : r.text = "string" <;> simp_all [FormFits, List.filter_eq_nil_iff]
      constructor
      · intro ok o member
        by_cases h : ((o.op = .plus ∨ o.op = .minus) ∨ o.op = .divide) ∨ o.op = .times
        · exact .inl h
        · exact .inr (ok o member (fun hp => h (.inl (.inl (.inl hp))))
            (fun hm => h (.inl (.inl (.inr hm)))) (fun hd => h (.inl (.inr hd))) (fun ht => h (.inr ht)))
      · intro ok o member hp hm hd ht
        exact (ok o member).resolve_left (fun h => h.elim (fun a => a.elim (fun b => b.elim hp hm) hd) ht)
    case list.short item ne ops =>
      simp only [Option.some.injEq, exists_eq_left', FormFits, and_true, List.append_eq_nil_iff,
        List.map_eq_nil_iff, List.filter_eq_nil_iff]
      constructor
      · rintro ⟨h1, h2⟩ o ho
        refine ⟨by simpa using h1 o ho, fun hf => ?_⟩
        cases ne
        · simp at h2; exact absurd hf (by simpa using h2 o ho)
        · rfl
      · intro h
        refine ⟨fun o ho => by simpa using (h o ho).1, ?_⟩
        cases ne
        · simp only [Bool.false_eq_true, ↓reduceIte, List.map_eq_nil_iff, List.filter_eq_nil_iff]
          intro o ho hf
          have := (h o ho).2 (by simpa using hf)
          cases this
        · simp
    case parts.defined parts op left right body =>
      cases hc : op.op.isComparison <;> cases hl : op.op.onList <;> by_cases hd : op.op = .divide <;>
        simp [FormFits, hc, hl, hd, List.append_eq_nil_iff,
          paramErrors_eq_nil_iff, fitErrors_eq_nil_iff, underscoreErrors_eq_nil_iff, ValidParams, and_assoc]
    all_goals
      simp [FormFits, List.append_eq_nil_iff, paramErrors_eq_nil_iff, fitErrors_eq_nil_iff,
        underscoreErrors_eq_nil_iff, ValidParams, and_assoc, List.filter_eq_nil_iff, Op.onList]

/-- No operation is declared twice exactly when the operations, after those already
seen, are all different and none was seen. -/
theorem opRepeats_eq_nil_iff : ∀ (seen rest : List ((String × Op) × Position)),
    opRepeats seen rest = [] ↔
      (rest.map (·.1)).Nodup ∧ ∀ x ∈ rest, ∀ y ∈ seen, y.1 ≠ x.1
  | seen, [] => by simp [opRepeats]
  | seen, ((type, op), position) :: rest => by
    unfold opRepeats
    cases h : seen.find? (·.1 == (type, op)) with
    | some y =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro _ hall
      exact hall ((type, op), position) (by simp) y (List.mem_of_find?_eq_some h)
        (by simpa using List.find?_some h)
    | none =>
      simp only
      rw [opRepeats_eq_nil_iff]
      have hnone := List.find?_eq_none.mp h
      simp only [List.map_cons, List.nodup_cons, List.mem_map, List.forall_mem_cons,
        List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨hnd, hall⟩
        refine ⟨⟨?_, hnd⟩, fun y hy => by simpa using hnone y hy, fun x hx y hy => hall x hx y (Or.inl hy)⟩
        rintro ⟨x, hx, heq⟩
        exact hall x hx _ (Or.inr rfl) heq.symm
      · rintro ⟨⟨hnot, hnd⟩, _, hall⟩
        refine ⟨hnd, fun x hx y hy => ?_⟩
        rcases hy with hy | rfl
        · exact hall x hx y hy
        · intro heq; exact hnot ⟨x, hx, heq.symm⟩

/-- What `canResolve` finds can be worked out depends on itself nowhere, when all it
is given does not. -/
theorem canResolve_sound (file : File) (known : List Node)
    (hknown : ∀ m ∈ known, Acc (DependsOn file) m) (n : Node)
    (h : canResolve file known n = true) : Acc (DependsOn file) n := by
  refine Acc.intro n fun a ha => ?_
  unfold canResolve at h
  have := List.all_eq_true.mp h a ha
  simp only [Bool.or_eq_true, List.contains_iff_mem, List.isEmpty_iff] at this
  rcases this with hk | hnil
  · exact hknown a hk
  · exact Acc.intro a fun b hb => by
      unfold DependsOn at hb; rw [hnil] at hb; cases hb

/-- Everything `resolvedFrom` finds depends on itself nowhere, when all it starts
from does not. -/
theorem resolvedFrom_sound (file : File) : ∀ (known : List Node),
    (∀ m ∈ known, Acc (DependsOn file) m) →
      ∀ n ∈ resolvedFrom file known, Acc (DependsOn file) n := by
  intro known
  induction known using resolvedFrom.induct file with
  | case1 known added hadded =>
    intro hknown
    rw [resolvedFrom]; refine (ite_eq_left hadded).symm ▸ ?_
    exact hknown
  | case2 known added hne ih =>
    intro hknown
    rw [resolvedFrom]; refine (ite_eq_right hne).symm ▸ ?_
    apply ih
    intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · exact hknown m hm
    · simp only [added, List.mem_filter, Bool.and_eq_true] at hm
      exact canResolve_sound file known hknown m hm.2.2

/-- What `resolvedFrom` gives contains what it starts from, and every node of the file
it leaves out cannot be worked out given it. -/
theorem resolvedFrom_closed (file : File) : ∀ (known : List Node),
    (∀ m ∈ known, m ∈ resolvedFrom file known) ∧
      ∀ n ∈ file.nodes, n ∉ resolvedFrom file known →
        canResolve file (resolvedFrom file known) n = false := by
  intro known
  induction known using resolvedFrom.induct file with
  | case1 known added hadded =>
    rw [resolvedFrom]; refine (ite_eq_left hadded).symm ▸ ?_
    refine ⟨fun m hm => hm, fun n hn hout => ?_⟩
    cases hc : canResolve file known n
    · rfl
    · have : n ∈ added := by
        simp only [added, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true']
        exact ⟨hn, by simpa using hout, hc⟩
      rw [hadded] at this
      simp at this
  | case2 known added hne ih =>
    rw [resolvedFrom]; refine (ite_eq_right hne).symm ▸ ?_
    exact ⟨fun m hm => ih.1 m (List.mem_append_left _ hm), ih.2⟩

/-- A node that depends on something is declared in the file. -/
theorem mem_nodes_of_deps (file : File) (n : Node) (h : n.deps file ≠ []) : n ∈ file.nodes := by
  unfold File.nodes
  rw [List.mem_append]
  cases n with
  | value name =>
    simp only [Node.deps] at h
    cases hv : file.values.find? (·.name.text == name) with
    | none => rw [hv] at h; exact absurd rfl h
    | some v =>
      left
      have hname : v.name.text = name := by simpa using List.find?_some hv
      exact List.mem_append_left _ (List.mem_map.mpr ⟨v, List.mem_of_find?_eq_some hv, by rw [hname]⟩)
  | fn name =>
    simp only [Node.deps] at h
    cases hf : file.fnNamed? name with
    | none => rw [hf] at h; exact absurd rfl h
    | some f =>
      rw [hf] at h
      by_cases he : f.entry = true
      · simp [he] at h
      · right
        have hname : f.name.text = name := by simpa using List.find?_some hf
        rw [List.mem_filterMap]
        exact ⟨f, List.mem_of_find?_eq_some hf, by simp [he, hname]⟩
  | op type wanted =>
    simp only [Node.deps] at h
    split at h
    · rename_i x hx
      left
      apply List.mem_append_right
      obtain ⟨d, hd, hfd⟩ := List.exists_of_findSome?_eq_some hx
      rw [List.mem_filterMap]
      refine ⟨d, hd, ?_⟩
      split at hfd
      · rename_i o _ _ _ hform
        split at hfd
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rw [hc.1, hc.2]
        · cases hfd
      · cases hfd
    · exact absurd rfl h

/-- A node of the file is found to be worked out exactly when it does not depend on
itself (O8). -/
theorem mem_resolved_iff (file : File) (n : Node) (hn : n ∈ file.nodes) :
    n ∈ resolved file ↔ Acc (DependsOn file) n := by
  unfold resolved
  constructor
  · exact resolvedFrom_sound file [] (by simp) n
  · intro h
    induction h with
    | intro n _ ih =>
      refine Classical.byContradiction fun hout => ?_
      have hc := (resolvedFrom_closed file []).2 n hn hout
      simp only [canResolve, List.all_eq_false, Bool.or_eq_true, List.contains_iff_mem,
        List.isEmpty_iff, not_or] at hc
      obtain ⟨d, hd, hnot, hne⟩ := hc
      exact hnot (ih d hd (mem_nodes_of_deps file d hne))

/-- The checker finds no loop exactly when every node of the file is worked out. -/
theorem loopErrors_eq_nil_iff (file : File) :
    loopErrors file = [] ↔ ∀ n ∈ file.nodes, n ∈ resolved file := by
  unfold loopErrors
  dsimp only
  split
  · rename_i h
    simp only [true_iff]
    intro n hn
    have := List.filter_eq_nil_iff.mp h n hn
    simpa using this
  · rename_i n rest h
    simp only [List.map_cons, reduceCtorEq, false_iff]
    have hm : n ∈ file.nodes.filter (fun n => !(resolved file).contains n) := by
      rw [h]; simp
    simp only [List.mem_filter, Bool.not_eq_true'] at hm
    intro hall
    have := List.contains_iff_mem.mpr (hall n hm.1)
    rw [hm.2] at this
    cases this

/-- The checker finds no error in a type declaration exactly when it is valid and its
type can be written. -/
theorem limitErrors_eq_nil_iff (t : TypeDecl) : limitErrors t = [] ↔ limitsOK t = true := by
  unfold limitErrors
  by_cases h : limitsOK t = true <;> simp [h]

theorem rangedOpErrors_eq_nil_iff (file : File) (t : TypeDecl) :
    rangedOpErrors file t = [] ↔ rangedOpsOK file t = true := by
  unfold rangedOpErrors
  by_cases h : rangedOpsOK file t = true
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte, iff_false]
    split <;> simp_all

theorem typeErrors_eq_nil_iff (file : File) (w : List String) (t : TypeDecl) :
    typeErrors file w t = [] ↔ ValidTypeDecl file t ∧ t.name.text ∈ w := by
  unfold typeErrors ValidTypeDecl
  simp only [List.append_eq_nil_iff, Option.toList_eq_nil_iff, typeNameError?_eq_none_iff]
  rw [← bodyErrors_eq_nil_iff]
  have hb' : (if builtinNames.contains t.name.text then [({
      id := .M12
      message := s!"`{t.name.text}` is built in, so a type cannot take its name"
      position := t.name.position
      found := .text t.name.text
      fix := "a different name" } : Error)] else []) = [] ↔ t.name.text ∉ builtinNames := by
    by_cases h : builtinNames.contains t.name.text = true
    · simp only [h, ↓reduceIte, reduceCtorEq, false_iff, Decidable.not_not]
      exact List.contains_iff_mem.mp h
    · simp only [h, Bool.false_eq_true, ↓reduceIte, true_iff]
      exact fun hm => h (List.contains_iff_mem.mpr hm)
  rw [hb']
  cases hb : bodyErrors file t with
  | nil =>
    simp only [limitErrors_eq_nil_iff, rangedOpErrors_eq_nil_iff]
    simp [and_assoc]
    exact fun _ _ => ⟨fun ⟨a, b, c⟩ => ⟨b, c, a⟩, fun ⟨b, c, a⟩ => ⟨a, b, c⟩⟩
  | cons e es => simp

/-- Following parts gives no error exactly when it reaches some type. -/
theorem followAnyErrors_eq_nil_iff (file : File) (head : Name) (whole : List Name) :
    ∀ (type : String) (parts : List Name),
    followAnyErrors file head whole type parts = [] ↔ (followParts file type parts).isSome
  | _, [] => by simp [followAnyErrors, followParts]
  | type, part :: parts => by
    simp only [followAnyErrors, followParts]
    cases ht : file.typeNamed? type with
    | none => simp
    | some t =>
      obtain ⟨tn, body⟩ := t
      cases body with
      | parts ps =>
        simp only
        cases hp : ps.find? (·.name.text == part.text) with
        | none => simp
        | some p => exact followAnyErrors_eq_nil_iff file head whole p.type.text parts
      | stored _ => simp
      | choices _ => simp
      | range item =>
        simp only
        split
        · exact followAnyErrors_eq_nil_iff file head whole item.text parts
        · simp
      | list item _ =>
        simp only
        by_cases hf : part.text = "first"
        · by_cases hd : file.declaredOps.contains (type, .first) = true
          · simp only [hf, hd, beq_self_eq_true, Bool.and_self, ↓reduceIte]
            exact followAnyErrors_eq_nil_iff file head whole item.text parts
          · have hd' : (type, Op.first) ∉ file.declaredOps := by simpa using hd
            simp [hf, hd', File.countPartResult?]
        · have hfb : (part.text == "first") = false := by simpa using hf
          simp only [hfb, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          split <;> rename_i selected
          · simp only [selected]
            exact followAnyErrors_eq_nil_iff file head whole _ parts
          · simp [selected]

/-- The checker agrees with the platform argument rule in a refined scope. -/
theorem scopedArgErrors_eq_nil_iff (file : File) (scope : ValueScope) (type : String)
    (value : Value) : argErrors file scope type value = [] ↔ ScopedArgFits file scope type value := by
  cases value with
  | path head parts =>
    simp only [argErrors, ScopedArgFits]
    cases known : nameType file scope.values head.text with
    | none => simp
    | some declared =>
      cases projected : scope.follow file head parts with
      | some actual => by_cases h : type = "any" <;> simp [h]
      | none =>
        simp only [reduceCtorEq, false_and, exists_false, and_false]
        cases active : scope.choices.lookup head.text with
        | none =>
          have missing : followParts file declared parts = none := by
            cases parts <;> simpa [ValueScope.follow, known, active] using projected
          simp [active, followAnyErrors_eq_nil_iff, missing]
        | some choice =>
          have missing : followScopedErrors file scope head parts declared declared ≠ [] := by
            rw [Ne, followScopedErrors_eq_nil_iff file scope head parts declared declared known, projected]
            simp
          simpa [active] using missing
  | _ => simp [argErrors, ScopedArgFits]

/-- The same rule in an ordinary function step, where no choice has been refined. -/
theorem argErrors_eq_nil_iff (file : File) (env : List (String × String)) (type : String)
    (v : Value) : argErrors file env type v = [] ↔ ArgFits file env type v := by
  rw [scopedArgErrors_eq_nil_iff]
  cases v with
  | path head parts =>
    cases known : nameType file env head.text <;> simp [ScopedArgFits, ArgFits, ValueScope.follow_empty, known]
  | _ => rfl

/-- The checker finds no error in a call's values exactly when they fit. -/
theorem argsErrors_eq_nil_iff (file : File) (env : List (String × String)) (contract operation : Name)
    (params : List ParamDecl) (arguments : List Value) :
    argsErrors file env contract operation params arguments = [] ↔ ArgsFit file env params arguments := by
  unfold argsErrors ArgsFit
  by_cases h : params.length = arguments.length
  · simp [h, List.flatMap_eq_nil_iff, argErrors_eq_nil_iff]
  · simp [h]

/-- The checker finds no error in a call's operation and values exactly when it fits. -/
theorem callErrors_eq_nil_iff (file : File) (env : List (String × String)) (contract operation : Name)
    (arguments : List Value) :
    callErrors file env contract operation arguments = [] ↔
      CallFits file env contract.text operation.text arguments := by
  unfold callErrors CallFits
  cases file.contractNamed? contract.text with
  | none => simp
  | some c =>
    simp only
    cases c.opNamed? operation.text with
    | none => simp
    | some o => exact argsErrors_eq_nil_iff file env contract operation o.params arguments

theorem dupErrors_eq_nil_iff (env : List (String × String)) (name : Name) :
    dupErrors env name = [] ↔ name.text ∉ env.map (·.1) := by
  unfold dupErrors
  by_cases h : (env.map (·.1)).contains name.text = true
  · simp only [h, ↓reduceIte, reduceCtorEq, false_iff, Decidable.not_not]
    exact List.contains_iff_mem.mp h
  · simp only [h, Bool.false_eq_true, ↓reduceIte, true_iff]
    exact fun hm => h (List.contains_iff_mem.mpr hm)

theorem letTypeErrors_eq_nil_iff (file : File) (type : Name) :
    letTypeErrors file type = [] ↔ ¬ IsPrimitive type.text ∧ (file.typeNamed? type.text).isSome := by
  unfold letTypeErrors
  by_cases hp : isPrimitive type.text = true
  · simp [hp, (isPrimitive_iff _).mp hp]
  · have hnp : ¬ IsPrimitive type.text := fun h => hp ((isPrimitive_iff _).mpr h)
    by_cases hd : isDeclared file type.text = true
    · simp [hp, hd, hnp, (isDeclared_iff _ _).mp hd]
    · have hs : ¬ (file.typeNamed? type.text).isSome := fun h => hd ((isDeclared_iff _ _).mpr h)
      simp [hp, hd, hs]

theorem needCallErrors_eq_nil_iff (file : File) (needs : List String) (contract operation : Name) :
    needCallErrors file needs contract operation = [] ↔
      (file.contractNamed? contract.text).isSome ∧ contract.text ∈ needs := by
  unfold needCallErrors
  by_cases hs : (file.contractNamed? contract.text).isSome = true
  · by_cases hn : needs.contains contract.text = true
    · simp [hs, List.contains_iff_mem.mp hn]
    · have hm : contract.text ∉ needs := fun h => hn (List.contains_iff_mem.mpr h)
      simp [hs, hm]
  · simp [hs]

theorem askErrors_eq_nil_iff (file : File) (contract operation type : Name) :
    askErrors file contract operation type = [] ↔ AskFits file contract.text operation.text type.text := by
  unfold askErrors AskFits
  cases file.contractNamed? contract.text with
  | none => simp
  | some c =>
    simp only
    cases c.opNamed? operation.text with
    | none => simp
    | some o => by_cases h : o.result.text = type.text <;> simp [h]

theorem askNameErrors_eq_nil_iff (env : List (String × String)) (name : Name) :
    askNameErrors env name = [] ↔ AskName env name.text := by
  unfold askNameErrors AskName
  by_cases h : name.text = "_"
  · simp [h]
  · have hb : (name.text == "_") = false := by simpa using h
    simp [hb, h, lowerNameError?_eq_none_iff, dupErrors_eq_nil_iff]

theorem dropErrors_eq_nil_iff (file : File) (contract operation : Name) :
    dropErrors file contract operation = [] ↔ DropsNothing file contract.text operation.text := by
  unfold dropErrors DropsNothing
  cases file.contractNamed? contract.text with
  | none => simp
  | some c =>
    simp only
    cases c.opNamed? operation.text with
    | none => simp
    | some o => by_cases h : o.result.text = "unit" <;> simp [h]

theorem answerArgErrors_eq_nil_iff (file : File) (env : List (String × String)) (type : String) (v : Value) :
    answerArgErrors file env type v = [] ↔ AnswerArgFits file env type v := by
  unfold answerArgErrors AnswerArgFits
  by_cases h : type = "any"
  · subst h; simp [argErrors_eq_nil_iff]
  · have hb : (type == "any") = false := by simpa using h
    simp [hb, h, fitErrors_eq_nil_iff]

theorem answerErrors_eq_nil_iff (file : File) (env : List (String × String)) (contract operation : Name)
    (arguments : List Value) (value : Value) :
    answerErrors file env contract operation arguments value = [] ↔
      AnswerFits file env contract.text operation.text arguments value := by
  unfold answerErrors AnswerFits
  cases hc : file.contractNamed? contract.text with
  | none => simp
  | some c =>
    cases ho : c.opNamed? operation.text with
    | none => simp [ho]
    | some o =>
      by_cases hu : o.result.text = "unit"
      · simp [ho, hu]
      · have hb : (o.result.text == "unit") = false := by simpa using hu
        by_cases hl : o.params.length = arguments.length
        · simp [ho, hb, hu, hl, List.flatMap_eq_nil_iff, answerArgErrors_eq_nil_iff, fitErrors_eq_nil_iff]
        · simp [ho, hb, hl]

/-- The checker finds no error in `main`'s steps exactly when they are valid. -/
theorem stepsErrors_eq_nil_iff (file : File) (needs : List String) (result : String)
    (returnValue : Value) : ∀ (env : List (String × String)) (steps : List Step),
    stepsErrors file needs result returnValue env steps = [] ↔
      ValidSteps file needs result returnValue env steps
  | env, [] => by simp only [stepsErrors, ValidSteps]; exact fitErrors_eq_nil_iff file false env _ _
  | env, .bind name type value :: steps => by
    simp only [stepsErrors, ValidSteps, List.append_eq_nil_iff, Option.toList_eq_nil_iff,
      lowerNameError?_eq_none_iff, stepsErrors_eq_nil_iff file needs result returnValue _ steps]
    have hdup : (if (env.map (·.1)).contains name.text then [({
        id := .M11
        message := s!"`{name.text}` is already declared in `main`"
        position := name.position
        found := .text name.text
        fix := "a different name" } : Error)] else []) = [] ↔ name.text ∉ env.map (·.1) := by
      by_cases h : (env.map (·.1)).contains name.text = true
      · simp only [h, ↓reduceIte, reduceCtorEq, false_iff, Decidable.not_not]
        exact List.contains_iff_mem.mp h
      · simp only [h, Bool.false_eq_true, ↓reduceIte, true_iff]
        exact fun hm => h (List.contains_iff_mem.mpr hm)
    rw [hdup]
    by_cases hp : isPrimitive type.text = true
    · have := (isPrimitive_iff _).mp hp
      simp [hp, this]
    · have hnp : ¬ IsPrimitive type.text := fun h => hp ((isPrimitive_iff _).mpr h)
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
      by_cases hd : isDeclared file type.text = true
      · have hs := (isDeclared_iff _ _).mp hd
        simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.map_eq_nil_iff,
          fitErrors_eq_nil_iff]
        simp [hnp, hs, and_assoc]
      · have hs : ¬ (file.typeNamed? type.text).isSome := fun h => hd ((isDeclared_iff _ _).mpr h)
        simp [hd, hs]
  | env, .ask name type contract operation arguments :: steps => by
    simp only [stepsErrors, ValidSteps, List.append_eq_nil_iff, askNameErrors_eq_nil_iff,
      letTypeErrors_eq_nil_iff,
      needCallErrors_eq_nil_iff, List.map_eq_nil_iff, callErrors_eq_nil_iff, askErrors_eq_nil_iff,
      stepsErrors_eq_nil_iff file needs result returnValue _ steps, and_assoc]
  | env, .call contract operation arguments :: steps => by
    simp only [stepsErrors, ValidSteps, List.append_eq_nil_iff, List.map_eq_nil_iff,
      callErrors_eq_nil_iff, dropErrors_eq_nil_iff, stepsErrors_eq_nil_iff file needs result returnValue env steps]
    by_cases hs : (file.contractNamed? contract.text).isSome = true
    · by_cases hn : needs.contains contract.text = true
      · have hm := List.contains_iff_mem.mp hn
        simp [hs, hm, and_assoc]
      · have hm : contract.text ∉ needs := fun h => hn (List.contains_iff_mem.mpr h)
        simp [hs, hm]
    · simp [hs]

/-- The checker finds no error in a need exactly when it names a declared contract. -/
theorem needErrors_eq_nil_iff (file : File) (need : Name) :
    needErrors file need = [] ↔ (file.contractNamed? need.text).isSome := by
  unfold needErrors
  by_cases h : (file.contractNamed? need.text).isSome = true <;> simp [h]

/-- A single error when `b` holds: none exactly when it does not. -/
theorem ite_single_nil (b : Bool) (e : Error) : ((if b = true then [e] else []) = []) ↔ b = false := by
  cases b <;> simp

/-- A single error unless `b` holds: none exactly when it does. -/
theorem ite_nil_single (b : Bool) (e : Error) : ((if b = true then [] else [e]) = []) ↔ b = true := by
  cases b <;> simp

/-- The checker finds no error in a function's parameter exactly when it is valid. -/
theorem fnParamErrors_eq_nil_iff (file : File) (p : ParamDecl) :
    fnParamErrors file p = [] ↔
      ValidLowerName p.name.text ∧ (file.typeNamed? p.type.text).isSome := by
  unfold fnParamErrors
  simp only [List.append_eq_nil_iff, Option.toList_eq_nil_iff, lowerNameError?_eq_none_iff]
  apply and_congr Iff.rfl
  by_cases hd : isDeclared file p.type.text = true
  · simp [hd, (isDeclared_iff _ _).mp hd]
  · have hs : ¬ (file.typeNamed? p.type.text).isSome := fun h => hd ((isDeclared_iff _ _).mpr h)
    simp [hd, hs]

/-- The operand checks accept exactly well-typed clauses. -/
theorem clauseLiteralErrors_iff (representation : String) (n : Name) :
    clauseLiteralErrors representation n = [] ↔ ValidClauseLiteral representation n.text := by
  simp [clauseLiteralErrors, ValidClauseLiteral, isNumeral_iff, and_assoc]

theorem clauseErrors_iff (representation name : String) (parameter : Option String) (c : Option Predicate) :
    clauseErrors representation name parameter c = [] ↔ ValidClause representation name parameter c := by
  cases c with
  | none => simp [clauseErrors, ValidClause]
  | some c =>
    cases h : c.parameter <;>
      simp [clauseErrors, ValidClause, h, List.flatMap_eq_nil_iff, clauseLiteralErrors_iff, and_assoc]

theorem namedRequirementErrors_iff (file : File) (f : FnDecl) (ps : List ParamDecl) (c : Predicate) :
    namedRequirementErrors file f ps c = [] ↔ ValidNamedRequirement file ps c := by
  unfold namedRequirementErrors ValidNamedRequirement
  cases h : ps.find? (·.name.text == c.subject.text) with
  | none => simp
  | some p =>
    by_cases numeric : intBacked file p.type.text = true
    · simp [numeric, clauseErrors_iff]
    · simp [numeric]

private theorem mixedRequirementErrors_iff (file : File) (f : FnDecl) (c : Predicate) :
    mixedRequirementErrors file f c = [] ↔ ValidMixedRequirement file f c := by
  cases h : c.sumField.isSome <;>
    simp [mixedRequirementErrors, ValidMixedRequirement, h, namedRequirementErrors_iff]

private theorem rangeRequirementErrors_iff (file : File) (f : FnDecl) (c : Predicate) :
    rangeRequirementErrors file f c = [] ↔ ValidRangeRequirement file f c := by
  unfold rangeRequirementErrors ValidRangeRequirement
  cases hs : c.sumField with
  | some _ => simp [hs, mixedRequirementErrors_iff, ValidMixedRequirement]
  | none =>
    cases literal : c.fieldLiteral with
    | some value =>
      cases ty : fieldLiteralType file f c <;>
        simp [hs, literal, ValidFieldLiteral, ty, Bool.and_eq_true, fitErrors_eq_nil_iff]
      split <;> simp_all [fitErrors_eq_nil_iff]
    | none =>
      cases hf : c.field with
      | none => simp [hs, literal, namedRequirementErrors_iff]
      | some field =>
        cases ht : requirementFieldType file f.params c <;> simp [hs, literal, clauseErrors_iff]

private theorem rangeGuaranteeErrors_iff (file : File) (f : FnDecl) (c : Predicate) :
    rangeGuaranteeErrors file f c = [] ↔ ValidRangeGuarantee file f c := by
  unfold rangeGuaranteeErrors ValidRangeGuarantee
  cases hs : c.fields with
  | some _ => simp [hs, fieldEqualityErrors]
  | none =>
    cases hf : c.field with
    | none => by_cases hi : intBacked file f.result.text = true <;> simp [hs, hi, clauseErrors_iff]
    | some field =>
      cases ht : guaranteeFieldType file f c <;> simp [hs, clauseErrors_iff]

/-- Signatures and clause operands meet K1–K3 exactly when the checker accepts. -/
theorem specificationErrors_iff (file : File) (f : FnDecl) :
    specificationErrors file f = [] ↔ ValidClauses file f := by
  by_cases hr : usesFieldRanges file f = true
  · cases he : f.entry <;>
      simp [specificationErrors, ValidClauses, hr, he, List.flatMap_eq_nil_iff,
        rangeRequirementErrors_iff, rangeGuaranteeErrors_iff]
  have hr' : usesFieldRanges file f = false := by simpa using hr
  cases hs : usesMixedRequirements file f with
  | true => simp [specificationErrors, ValidClauses, hr', hs, fieldEqualityErrors, List.flatMap_eq_nil_iff, mixedRequirementErrors_iff]
  | false =>
    cases hf : f.post.any (·.fields.isSome) with
    | true =>
      cases hp : f.pre.isEmpty <;>
        simp [specificationErrors, ValidClauses, hr', hs, hf, hp, fieldEqualityErrors, List.flatMap_eq_nil_iff]
    | false =>
      simp only [specificationErrors, ValidClauses, hr', hs, hf, Bool.false_or,
        Bool.false_eq_true, ↓reduceIte]
      split
      · split
        · split <;> simp_all [List.flatMap_eq_nil_iff, clauseErrors_iff, and_assoc]
        · split <;> simp_all [List.flatMap_eq_nil_iff, namedRequirementErrors_iff, clauseErrors_iff, and_assoc]
      · simp


/-- The checker finds no error in a function exactly when it is valid. -/
theorem fnNameErrors_eq_nil_iff (file : File) (f : FnDecl) :
    fnNameErrors file f = [] ↔ FnNameOK file f := by
  unfold fnNameErrors FnNameOK ValidMethod
  cases hm : f.method
  · simp [lowerNameError?_eq_none_iff]
  · cases hp : f.params with
    | nil => simp
    | cons recv rest =>
      simp only [ite_true, List.append_eq_nil_iff, Option.toList_eq_nil_iff,
        lowerNameError?_eq_none_iff, ite_single_nil, ite_nil_single]
      simp [Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, lowerNameError?_eq_none_iff, and_assoc]

theorem fnErrors_eq_nil_iff (file : File) (f : FnDecl) : fnErrors file f = [] ↔ ValidFn file f := by
  unfold fnErrors ValidFn
  simp only [List.append_eq_nil_iff, Option.toList_eq_nil_iff, lowerNameError?_eq_none_iff,
    fnNameErrors_eq_nil_iff, specificationErrors_iff,
    walk_eq_nil_iff, fnParamErrors_eq_nil_iff, needErrors_eq_nil_iff, stepsErrors_eq_nil_iff,
    List.map_eq_nil_iff, List.filter_eq_nil_iff, List.not_mem_nil, false_implies, implies_true,
    and_true, id, ite_single_nil, ite_nil_single, isDeclared_iff]
  have hused : (∀ n ∈ f.needs, ¬ (!(f.calledPlatforms file).contains n.text) = true) ↔
      ∀ n ∈ f.needs, n.text ∈ f.calledPlatforms file := by
    simp [List.contains_iff_mem]
  rw [hused]
  have hvalue : (file.values.map (·.name.text)).contains f.name.text = false ↔
      f.name.text ∉ file.values.map (·.name.text) := by
    rw [← Bool.not_eq_true, List.contains_iff_mem]
  have hmain : (f.name.text == "main" && (!f.entry || decide (1 < f.params.length))) = false ↔
      (f.name.text = "main" → f.entry = true ∧ f.params.length ≤ 1) := by
    cases f.entry <;> by_cases h : f.name.text = "main" <;> simp [h]
  have hexit : (f.name.text == "main" && !exitCodeType file f.result.text) = false ↔
      (f.name.text = "main" → ExitCodeType file f.result.text) := by
    rw [← exitCodeType_iff]
    by_cases h : f.name.text = "main" <;> simp [h]
  have hparams : (!f.entry && f.params.isEmpty) = false ↔ (f.entry = false → f.params ≠ []) := by
    cases f.entry <;> cases f.params <;> simp
  have hneeds : (!f.entry && !f.needs.isEmpty) = false ↔ (f.entry = false → f.needs = []) := by
    cases f.entry <;> cases f.needs <;> simp
  rw [hvalue, hmain, hexit, hparams, hneeds]
  simp only [and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hc, h12, h13⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h13, hc, h12⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h13, hc, h12⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hc, h12, h13⟩

/-- The checker finds no error in a contract's parameter exactly when it is valid. -/
theorem contractParamErrors_eq_nil_iff (file : File) (p : ParamDecl) :
    contractParamErrors file p = [] ↔ ValidParam file p := by
  unfold contractParamErrors ValidParam
  simp only [List.append_eq_nil_iff, Option.toList_eq_nil_iff, lowerNameError?_eq_none_iff]
  apply and_congr Iff.rfl
  by_cases ha : p.type.text = "any"
  · simp [ha]
  · by_cases hd : isDeclared file p.type.text = true
    · simp [ha, hd, (isDeclared_iff _ _).mp hd]
    · have hs : ¬ (file.typeNamed? p.type.text).isSome := fun h => hd ((isDeclared_iff _ _).mpr h)
      simp [ha, hd, hs]

/-- The checker finds no error in a contract's operation exactly when it is valid. -/
theorem contractOpErrors_eq_nil_iff (file : File) (o : ContractOpDecl) :
    contractOpErrors file o = [] ↔ ValidContractOp file o := by
  unfold contractOpErrors ValidContractOp
  simp only [List.append_eq_nil_iff, Option.toList_eq_nil_iff, lowerNameError?_eq_none_iff,
    walk_eq_nil_iff, contractParamErrors_eq_nil_iff, List.not_mem_nil, false_implies,
    implies_true, and_true, and_assoc]
  by_cases hu : o.result.text = "unit" <;> simp [hu, isDeclared_iff, Option.isSome_iff_ne_none]

/-- The checker finds no error of a contract's own exactly when it is valid. -/
theorem contractErrors_eq_nil_iff (file : File) (c : ContractDecl) :
    contractErrors file c = [] ↔ ValidContractDecl file c := by
  unfold contractErrors ValidContractDecl
  simp only [List.append_eq_nil_iff, Option.toList_eq_nil_iff, typeNameError?_eq_none_iff,
    walk_eq_nil_iff, contractOpErrors_eq_nil_iff, List.not_mem_nil, false_implies,
    implies_true, and_true, and_assoc]
  apply and_congr Iff.rfl
  by_cases hb : builtinNames.contains c.name.text = true
  · have := List.contains_iff_mem.mp hb
    simp [this]
  · have hb' : c.name.text ∉ builtinNames := fun h => hb (List.contains_iff_mem.mpr h)
    by_cases ht : (file.types.map (·.name.text)).contains c.name.text = true
    · have := List.contains_iff_mem.mp ht
      simp [this]
    · have ht' : c.name.text ∉ file.types.map (·.name.text) := fun h => ht (List.contains_iff_mem.mpr h)
      simp only [hb, ht, Bool.or_self, Bool.false_eq_true, ↓reduceIte, true_and]
      exact ⟨fun h => ⟨hb', ht', h⟩, fun h => h.2.2⟩

/-- No second `main` exactly when there is at most one. -/
theorem mainRepeats_eq_nil_iff (file : File) : mainRepeats file = [] ↔ file.mains.length ≤ 1 := by
  unfold mainRepeats
  cases file.mains with
  | nil => simp
  | cons first rest => simp

/-- The checker finds no C6 error in a platform exactly when it declares something. -/
theorem platformEmptyErrors_eq_nil_iff (p : PlatformDecl) : platformEmptyErrors p = [] ↔ p.items ≠ [] := by
  unfold platformEmptyErrors
  cases h : p.items <;> simp

/-- A walk over items one after another is a walk over the first, then over the
rest with what the first left seen. -/
theorem walk_append {α : Type} (key : α → Name) (own : α → List Error) (id : ErrorId)
    (what : String) : ∀ (seen : List (String × Position)) (xs ys : List α),
    walk key own id what seen (xs ++ ys) =
      walk key own id what seen xs ++ walk key own id what (seenAfter key seen xs) ys
  | seen, [], ys => by simp [walk, seenAfter]
  | seen, a :: xs, ys => by
    simp only [List.cons_append, walk, seenAfter, List.foldl_cons, List.append_assoc]
    rw [walk_append key own id what _ xs ys]
    rfl

/-- Over declarations, the checker finds no error exactly when it finds none among
the types, the values, the functions and the platforms, each walked on its own, and
none in an `op` line. -/
theorem checkDeclsInMode_eq_nil_iff (file : File) (w : List String) (matchFunctions : Bool) :
    ∀ (types values fns contracts : List (String × Position)) (decls : List Decl),
      checkDecls file w types values fns contracts decls matchFunctions = [] ↔
        walk (·.name) (typeErrors file w) .T4 "declaration" types
            (decls.flatMap Decl.typeDecls) = [] ∧
          walk (·.name) (valueErrors file) .V2 "declaration" values
            (decls.filterMap fun | .value v => some v | _ => none) = [] ∧
          (∀ d ∈ decls.filterMap (fun | .op d => some d | _ => none), opErrors file d = []) ∧
          (∀ f ∈ decls.filterMap (fun | .fn f => some f | _ => none), fnErrorsInMode file f matchFunctions = []) ∧
          walk (·.name) (fun _ => []) .F7 "function" fns
            (decls.filterMap fun | .fn f => if f.name.text == "main" then none else some f | _ => none) = [] ∧
          walk (·.name) (contractErrors file) .C1 "platform" contracts
            ((decls.filterMap fun | .platform p => some p | _ => none).map PlatformDecl.contract) = [] ∧
          ∀ p ∈ decls.filterMap (fun | .platform p => some p | _ => none), platformEmptyErrors p = []
  | _, _, _, _, [] => by simp [checkDecls, walk]
  | types, values, fns, contracts, .type t :: decls => by
    simp only [checkDecls, List.flatMap_cons, List.filterMap_cons, Decl.typeDecls, List.singleton_append,
      List.nil_append, walk, List.append_eq_nil_iff,
      checkDeclsInMode_eq_nil_iff file w matchFunctions _ values fns contracts decls, and_assoc]
  | types, values, fns, contracts, .platform p :: decls => by
    simp only [checkDecls, List.flatMap_cons, List.filterMap_cons, Decl.typeDecls, walk_append, walk,
      List.append_eq_nil_iff, checkDeclsInMode_eq_nil_iff file w matchFunctions _ values fns _ decls, List.forall_mem_append,
      List.forall_mem_cons, List.map_cons, and_assoc]
    constructor
    · rintro ⟨h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h13⟩
      exact ⟨h1, h6, h7, h8, h9, h10, h3, h4, h11, h5, h13⟩
    · rintro ⟨h1, h6, h7, h8, h9, h10, h3, h4, h11, h5, h13⟩
      exact ⟨h1, h3, h4, h5, h6, h7, h8, h9, h10, h11, h13⟩
  | types, values, fns, contracts, .value v :: decls => by
    simp only [checkDecls, List.flatMap_cons, List.filterMap_cons, Decl.typeDecls, List.nil_append, walk,
      List.append_eq_nil_iff, checkDeclsInMode_eq_nil_iff file w matchFunctions types _ fns contracts decls, and_assoc]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩; exact ⟨h3, h1, h2, h4, h5, h6, h7, h8, h9⟩
    · rintro ⟨h3, h1, h2, h4, h5, h6, h7, h8, h9⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  | types, values, fns, contracts, .op d :: decls => by
    simp only [checkDecls, List.flatMap_cons, List.filterMap_cons, Decl.typeDecls, List.nil_append,
      List.append_eq_nil_iff, checkDeclsInMode_eq_nil_iff file w matchFunctions types values fns contracts decls,
      List.forall_mem_cons, and_assoc]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨h2, h3, h1, h4, h5, h6, h7, h8⟩
    · rintro ⟨h2, h3, h1, h4, h5, h6, h7, h8⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  | types, values, fns, contracts, .fn f :: decls => by
    by_cases hm : f.name.text = "main"
    · simp only [checkDecls, List.flatMap_cons, List.filterMap_cons, Decl.typeDecls, List.nil_append, hm,
        beq_self_eq_true, ↓reduceIte, List.append_eq_nil_iff,
        checkDeclsInMode_eq_nil_iff file w matchFunctions types values fns contracts decls, List.forall_mem_cons, and_assoc]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩; exact ⟨h2, h3, h4, h1, h5, h6, h7, h8⟩
      · rintro ⟨h2, h3, h4, h1, h5, h6, h7, h8⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    · have hb : (f.name.text == "main") = false := by simpa using hm
      simp only [checkDecls, List.flatMap_cons, List.filterMap_cons, Decl.typeDecls, List.nil_append, hb,
        Bool.false_eq_true, ↓reduceIte, walk, List.append_eq_nil_iff,
        checkDeclsInMode_eq_nil_iff file w matchFunctions types values _ contracts decls, List.forall_mem_cons, and_assoc]
      constructor
      · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩; exact ⟨h3, h4, h5, h1, h6, h2, h7, h8, h9⟩
      · rintro ⟨h3, h4, h5, h1, h6, h2, h7, h8, h9⟩; exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  | types, values, fns, contracts, .test _ :: decls => by
    simp only [checkDecls, List.flatMap_cons, List.filterMap_cons, Decl.typeDecls, List.nil_append,
      checkDeclsInMode_eq_nil_iff file w matchFunctions types values fns contracts decls]

abbrev checkDecls_eq_nil_iff (file : File) (w : List String) :=
  checkDeclsInMode_eq_nil_iff file w false

/-- The checker finds no error in a test's lines exactly when they are valid. -/
theorem testLinesErrors_eq_nil_iff (file : File) (test : Name) :
    ∀ (env : List (String × String)) (ran : Bool) (lines : List TestLine),
    testLinesErrors file test env ran lines = [] ↔ ValidTestLines file env ran lines
  | _, ran, [] => by cases ran <;> simp [testLinesErrors, ValidTestLines]
  | env, ran, .bind name type value :: lines => by
    simp only [testLinesErrors, ValidTestLines, List.append_eq_nil_iff, Option.toList_eq_nil_iff,
      lowerNameError?_eq_none_iff, testLinesErrors_eq_nil_iff file test _ ran lines]
    have hdup : (if (env.map (·.1)).contains name.text then [({
        id := .M11
        message := s!"`{name.text}` is already declared in the test"
        position := name.position
        found := .text name.text
        fix := "a different name" } : Error)] else []) = [] ↔ name.text ∉ env.map (·.1) := by
      by_cases h : (env.map (·.1)).contains name.text = true
      · simp only [h, ↓reduceIte, reduceCtorEq, false_iff, Decidable.not_not]
        exact List.contains_iff_mem.mp h
      · simp only [h, Bool.false_eq_true, ↓reduceIte, true_iff]
        exact fun hm => h (List.contains_iff_mem.mpr hm)
    rw [hdup]
    by_cases hp : isPrimitive type.text = true
    · have := (isPrimitive_iff _).mp hp
      simp [hp, this]
    · have hnp : ¬ IsPrimitive type.text := fun h => hp ((isPrimitive_iff _).mpr h)
      simp only [hp, Bool.false_eq_true, ↓reduceIte]
      by_cases hd : isDeclared file type.text = true
      · have hs := (isDeclared_iff _ _).mp hd
        simp only [hd, Bool.not_true, Bool.false_eq_true, ↓reduceIte, fitErrors_eq_nil_iff]
        simp [hnp, hs, and_assoc]
      · have hs : ¬ (file.typeNamed? type.text).isSome := fun h => hd ((isDeclared_iff _ _).mpr h)
        simp [hd, hs]
  | env, ran, .run fn arguments :: lines => by
    simp only [testLinesErrors, ValidTestLines, List.append_eq_nil_iff,
      testLinesErrors_eq_nil_iff file test env true lines]
    have hran : ((if ran = true then [({
        id := .X2
        message := "a test can have only one call to an entry point"
        position := fn.position
        found := .text fn.text
        fix := "move this call into a test of its own" } : Error)] else []) = []) ↔ ran = false := by
      cases ran <;> simp
    rw [hran, and_assoc]
    apply and_congr Iff.rfl
    apply and_congr _ Iff.rfl
    cases hf : file.fnNamed? fn.text with
    | none => simp
    | some f =>
      simp only [Option.some.injEq, exists_eq_left']
      cases he : f.entry
      · simp
      · simp [callArgsErrors_eq_nil_iff]
  | env, ran, .answer contract operation arguments value :: lines => by
    simp only [testLinesErrors, ValidTestLines, List.append_eq_nil_iff, answerErrors_eq_nil_iff,
      testLinesErrors_eq_nil_iff file test env ran lines]
    cases ran <;> simp

/-- The checker finds no error in a test exactly when it is valid. -/
theorem testErrors_eq_nil_iff (file : File) (t : TestDecl) :
    testErrors file t = [] ↔ ValidTest file t := by
  simp only [testErrors, ValidTest, List.append_eq_nil_iff, Option.toList_eq_nil_iff,
    lowerNameError?_eq_none_iff, testLinesErrors_eq_nil_iff]

/-- Each operation as declared, without where it is written, is what the file
declares. -/
theorem opSyms_map (file : File) : file.opSyms.map (·.1) = file.declaredOps := by
  simp [File.opSyms, File.declaredOps, List.map_flatMap, Function.comp_def]

/-- The checker finds nothing unused in a declaration exactly when it is used. -/
theorem declUnused_eq_nil_iff (file : File) (uses : List Use) (d : Decl) :
    declUnused file uses d = [] ↔ DeclUsed file uses d := by
  cases d with
  | type t => simp [declUnused, DeclUsed, List.filter_eq_nil_iff]
  | value v => simp [declUnused, DeclUsed]
  | op d =>
    simp only [declUnused, DeclUsed, List.append_eq_nil_iff, List.map_eq_nil_iff,
      List.filter_eq_nil_iff]
    apply and_congr
    · simp
    · apply forall_congr'; intro p; apply forall_congr'; intro _
      by_cases hu : p.text = "_" <;> simp [hu]
  | fn f =>
    simp only [declUnused, DeclUsed, List.append_eq_nil_iff, List.map_eq_nil_iff,
      List.filter_eq_nil_iff, and_assoc]
    apply and_congr
    · cases he : f.entry <;> simp
    · simp
  | platform p =>
    simp only [declUnused, DeclUsed, List.append_eq_nil_iff, List.map_eq_nil_iff, List.filter_eq_nil_iff,
      List.flatMap_eq_nil_iff, PlatformTypeUsed, and_assoc]
    apply and_congr
    · cases h : p.ops.isEmpty
      · have : p.ops ≠ [] := by simpa using h
        simp [this]
      · have : p.ops = [] := by simpa using h
        simp [this]
    · apply and_congr (by simp)
      apply forall_congr'; intro dt; apply forall_congr'; intro _
      obtain ⟨d, t⟩ := dt
      cases d <;> simp [List.filter_eq_nil_iff]
  | test t => simp [declUnused, DeclUsed, List.filter_eq_nil_iff]

/-- The checker finds nothing unused exactly when every declaration is used. -/
theorem unusedErrors_eq_nil_iff (file : File) : unusedErrors file = [] ↔ AllUsed file := by
  simp only [unusedErrors, AllUsed, List.append_eq_nil_iff, List.flatMap_eq_nil_iff,
    declUnused_eq_nil_iff]
  apply and_congr Iff.rfl
  split <;> simp_all [List.any_eq_true]

-- #region check-eq-nil-iff
/-- The checker accepts a file exactly when it is valid: it reports no error for a
valid file, and at least one for every file that is not. -/
theorem check_eq_nil_iff (file : File) : check file false = [] ↔ Valid file := by
  unfold check Valid
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
  rw [List.map_eq_nil_iff, List.append_eq_nil_iff, List.append_eq_nil_iff, List.append_eq_nil_iff,
    List.append_eq_nil_iff, List.append_eq_nil_iff,
    checkDeclsInMode_eq_nil_iff, walk_eq_nil_iff, walk_eq_nil_iff, walk_eq_nil_iff, walk_eq_nil_iff,
    testsErrors, walk_eq_nil_iff,
    opRepeats_eq_nil_iff,
    opSyms_map,
    loopErrors_eq_nil_iff, mainRepeats_eq_nil_iff, unusedErrors_eq_nil_iff]
  simp only [File.types, File.values, File.ops, File.fns, File.contracts, typeErrors_eq_nil_iff,
    valueErrors_eq_nil_iff, opErrors_eq_nil_iff, fnErrorsInMode, Bool.false_eq_true, ↓reduceIte, fnErrors_eq_nil_iff, contractErrors_eq_nil_iff,
    File.platforms, platformEmptyErrors_eq_nil_iff,
    List.forall_mem_map, List.map_map, Function.comp_def, PlatformDecl.contract,
    testErrors_eq_nil_iff,
    mem_writable_iff,
    List.not_mem_nil, false_implies, implies_true, and_true]
  have hnodes : (∀ n ∈ file.nodes, n ∈ resolved file) ↔
      ∀ n ∈ file.nodes, Acc (DependsOn file) n :=
    ⟨fun h n hn => (mem_resolved_iff file n hn).mp (h n hn),
      fun h n hn => (mem_resolved_iff file n hn).mpr (h n hn)⟩
  rw [hnodes]
  simp only [imp_and, forall_and, File.otherFns, List.not_mem_nil, false_implies, implies_true,
    and_true, true_and, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15, h16, h17, h18, h19⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h13, h14, h7, h15, h8, h9, h10, h12, h16, h17, h18, h19⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h13, h14, h7, h15, h8, h9, h10, h12, h16, h17, h18, h19⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h12, h13, h14, h15, h16, h17, h18, h19⟩
-- #endregion check-eq-nil-iff
-- #endregion check-correct

end Buttermilk
