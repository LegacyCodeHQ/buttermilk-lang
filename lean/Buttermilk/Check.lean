import Buttermilk.File
import Buttermilk.Error
import Buttermilk.Valid

/-!
# Checking a file

Which declarations the language accepts (notebook: reference/types and
reference/values): T1–T11 and V1–V5. Errors come declaration by declaration, in the
order they are written. Within a type: what it is stored as, then its name (T3),
then whether it can be written (T9), then a repeated name (T4). Within a value: its
type and value, then its name (V1), then a repeated name (V2).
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
-- #endregion names

-- #region types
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
      fix := "a declared type, such as `Meters` for `type Meters: u8`" }]
    else if !isDeclared file part.type.text then [{
      id := .T10
      message := s!"`{part.type.text}` is not a declared type"
      position := part.type.position
      found := .text part.type.text
      fix := s!"declare it, `type {part.type.text}: u8`, or use a declared type" }]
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
      fix := "u8" }]
  | .parts parts => partsErrors file parts
  | .choices choices =>
    (if choices.length < 2 then [{
      id := .T11
      message := "a type with choices must have at least two"
      position := t.name.position
      found := .text t.name.text
      fix := "add a second choice, such as `on | off`" }] else []) ++
      walk (·.tag) (choiceErrors file) .T8 "choice" [] choices
-- #endregion types

-- #region writable
/-- Adding names not yet known, from a list of names, leaves fewer of them unknown. -/
theorem unknown_shrinks (names known added : List String)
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
    | .stored _ => true
    | .parts parts => parts.all (fun part => known.contains part.type.text)
    | .choices choices =>
      choices.any (fun choice => choice.parts.all (fun part => known.contains part.type.text))

/-- The names of the file's types that have a value that can be written: from those
in `known`, add every type that can be written given them, until none is added. -/
def writableFrom (file : File) (known : List String) : List String :=
  let added := (file.types.map (·.name.text)).filter
    (fun name => !known.contains name && canWrite file known name)
  if added = [] then known else writableFrom file (known ++ added)
termination_by (file.types.map (·.name.text)).filter (fun name => !known.contains name) |>.length
decreasing_by
  apply unknown_shrinks _ _ _ _ (by assumption)
  intro x hx
  simp only [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true'] at hx
  exact ⟨hx.1, hx.2.1⟩

/-- The names of the file's types that have a value that can be written (T9). -/
def writable (file : File) : List String := writableFrom file []
-- #endregion writable

-- #region values
mutual
/-- The errors in a value given the type of this name (V3, V5). -/
def fitErrors (file : File) : Value → String → List Error
  | .number text position, name =>
    let doesNotFit : List Error := [{
      id := .V5
      message := s!"`{text}` is not a `{name}`"
      position
      found := .text text
      fix := s!"a value a `{name}` can hold" }]
    match file.typeNamed? name with
    | some { body := .stored representation, .. } =>
      if isPrimitive representation.text && text.toList != [] &&
          text.toList.all (fun c => '0' ≤ c && c ≤ '9') && text.toNat! ≤ 255 then []
      else doesNotFit
    | _ => doesNotFit
  | .parts fields position, name =>
    match file.typeNamed? name with
    | some { body := .parts parts, .. } => fieldsErrors file fields parts position
    | _ => [{
        id := .V5
        message := s!"a `{name}` is not written with parts"
        position
        found := .text "("
        fix := s!"a value a `{name}` can hold" }]
  | .tag tag fields, name =>
    match file.typeNamed? name with
    | some { body := .choices choices, .. } =>
      match choices.find? (·.tag.text == tag.text) with
      | some choice => fieldsErrors file fields choice.parts tag.position
      | none => [{
          id := .V5
          message := s!"`{tag.text}` is not a choice of `{name}`"
          position := tag.position
          found := .text tag.text
          fix := s!"one of the choices of `{name}`" }]
    | _ => [{
        id := .V5
        message := s!"a `{name}` has no choices, so `{tag.text}` is not one"
        position := tag.position
        found := .text tag.text
        fix := s!"a value a `{name}` can hold" }]

/-- The errors in parts given for the parts declared: the same names, in order, each
value fitting its part's type (V3, V5). -/
def fieldsErrors (file : File) : List (Name × Value) → List PartDecl → Position → List Error
  | [], [], _ => []
  | (given, value) :: fields, part :: parts, position =>
    if given.text == part.name.text then
      fitErrors file value part.type.text ++ fieldsErrors file fields parts position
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
end

/-- A value declaration's own errors: its type, a primitive (T2) or not declared
(V4), or its value not fitting it; then its name (V1). -/
def valueErrors (file : File) (v : ValueDecl) : List Error :=
  (if isPrimitive v.type.text then [{
      id := .T2
      message := "a value's type must be a declared type, not a primitive"
      position := v.type.position
      found := .text v.type.text
      fix := "a declared type, such as `Celsius` for `type Celsius: u8`" }]
    else if !isDeclared file v.type.text then [{
      id := .V4
      message := s!"`{v.type.text}` is not a declared type"
      position := v.type.position
      found := .text v.type.text
      fix := s!"declare it, `type {v.type.text}: u8`, or use a declared type" }]
    else fitErrors file v.value v.type.text) ++
  (lowerNameError? .V1 "a value name" v.name.text v.name.position).toList
-- #endregion values

-- #region check
/-- A type declaration's own errors: what it is stored as, then its name (T3), then,
when what it is stored as is valid, whether it can be written (T9). -/
def typeErrors (file : File) (writableNames : List String) (t : TypeDecl) : List Error :=
  let body := bodyErrors file t
  body ++ (typeNameError? t.name.text t.name.position).toList ++
    (if body.isEmpty && !writableNames.contains t.name.text then [{
      id := .T9
      message := s!"no value of `{t.name.text}` can be written: it always needs another"
      position := t.name.position
      found := .text t.name.text
      fix := "add a choice that ends it, such as `| end`" }] else [])

/-- The errors in declarations, given the type and value names declared before them. -/
def checkDecls (file : File) (writableNames : List String) :
    List (String × Position) → List (String × Position) → List Decl → List Error
  | _, _, [] => []
  | types, values, .type t :: decls =>
    typeErrors file writableNames t ++ repeatError .T4 "declaration" types t.name ++
      checkDecls file writableNames (addSeen types t.name) values decls
  | types, values, .value v :: decls =>
    valueErrors file v ++ repeatError .V2 "declaration" values v.name ++
      checkDecls file writableNames types (addSeen values v.name) decls

/-- The errors in a file, declaration by declaration, in the order they are written.
None means it is accepted. -/
def check (file : File) : List Error :=
  checkDecls file (writable file) [] [] file.decls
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

/-- `isPrimitive` is the specification's primitive: `u8`, the only one so far. -/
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

/-- A type found by name is one of the file's types, with that name. -/
theorem typeNamed?_mem {file : File} {name : String} {t : TypeDecl}
    (h : file.typeNamed? name = some t) : t ∈ file.types ∧ t.name.text = name := by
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
    | parts ps =>
      simp only [hb, List.all_eq_true, List.contains_iff_mem] at h
      exact .parts hn hb (fun part hp => hknown _ (h part hp))
    | choices cs =>
      simp only [hb, List.any_eq_true, List.all_eq_true, List.contains_iff_mem] at h
      obtain ⟨choice, hc, hall⟩ := h
      exact .choice hn hb hc (fun part hp => hknown _ (hall part hp))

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
      ∀ n ∈ file.types.map (·.name.text), n ∉ writableFrom file known →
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

-- The checker finds no error in a value exactly when it fits its type (V3, V5).
mutual
theorem fitErrors_eq_nil_iff (file : File) : ∀ (v : Value) (name : String),
    fitErrors file v name = [] ↔ Fits file v name
  | .number text position, name => by
    unfold fitErrors
    cases hn : file.typeNamed? name with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro hf; cases hf; simp_all
    | some t =>
      obtain ⟨tn, body⟩ := t
      cases body with
      | stored r =>
        simp only
        constructor
        · intro h
          split at h
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨⟨⟨hp, hne⟩, hall⟩, hle⟩ := hc
            exact .number hn rfl ((isPrimitive_iff _).mp hp)
              ⟨by simpa using hne, by simpa using hall⟩ hle
          · simp at h
        · intro hf
          cases hf with
          | number hn' hb hp hnum hle =>
            rw [hn] at hn'; cases hn'; cases hb
            rw [ite_eq_left]
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨⟨(isPrimitive_iff _).mpr hp, by simpa using hnum.1⟩,
              by simpa using hnum.2⟩, hle⟩
      | parts ps =>
        simp only [reduceCtorEq, false_iff]
        intro hf; cases hf; simp_all
      | choices cs =>
        simp only [reduceCtorEq, false_iff]
        intro hf; cases hf; simp_all
  | .parts fields position, name => by
    unfold fitErrors
    cases hn : file.typeNamed? name with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro hf; cases hf; simp_all
    | some t =>
      obtain ⟨tn, body⟩ := t
      cases body with
      | parts ps =>
        simp only
        rw [fieldsErrors_eq_nil_iff file fields ps position]
        constructor
        · intro h; exact .parts hn rfl h
        · intro hf
          cases hf with
          | parts hn' hb hfp => rw [hn] at hn'; cases hn'; cases hb; exact hfp
      | stored r =>
        simp only [reduceCtorEq, false_iff]
        intro hf; cases hf; simp_all
      | choices cs =>
        simp only [reduceCtorEq, false_iff]
        intro hf; cases hf; simp_all
  | .tag tag fields, name => by
    unfold fitErrors
    cases hn : file.typeNamed? name with
    | none =>
      simp only [reduceCtorEq, false_iff]
      intro hf; cases hf; simp_all
    | some t =>
      obtain ⟨tn, body⟩ := t
      cases body with
      | choices cs =>
        simp only
        cases hc : cs.find? (·.tag.text == tag.text) with
        | none =>
          simp only [reduceCtorEq, false_iff]
          intro hf
          cases hf with
          | tag hn' hb hc' _ => rw [hn] at hn'; cases hn'; cases hb; simp_all
        | some choice =>
          simp only
          rw [fieldsErrors_eq_nil_iff file fields choice.parts tag.position]
          constructor
          · intro h; exact .tag hn rfl hc h
          · intro hf
            cases hf with
            | tag hn' hb hc' hfp =>
              rw [hn] at hn'; cases hn'; cases hb; rw [hc] at hc'; cases hc'; exact hfp
      | stored r =>
        simp only [reduceCtorEq, false_iff]
        intro hf; cases hf; simp_all
      | parts ps =>
        simp only [reduceCtorEq, false_iff]
        intro hf; cases hf; simp_all

theorem fieldsErrors_eq_nil_iff (file : File) : ∀ (fields : List (Name × Value))
    (parts : List PartDecl) (position : Position),
    fieldsErrors file fields parts position = [] ↔ FitsParts file fields parts
  | [], [], _ => by simp [fieldsErrors]; exact .nil
  | (given, value) :: fields, part :: parts, position => by
    unfold fieldsErrors
    by_cases hname : (given.text == part.name.text) = true
    · simp only [hname, ↓reduceIte, List.append_eq_nil_iff,
        fitErrors_eq_nil_iff file value, fieldsErrors_eq_nil_iff file fields parts position]
      constructor
      · rintro ⟨h1, h2⟩; exact .cons (by simpa using hname) h1 h2
      · intro hf; cases hf with | cons _ h1 h2 => exact ⟨h1, h2⟩
    · simp only [hname, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_iff]
      intro hf; cases hf with | cons heq _ _ => simp_all
  | [], _ :: _, _ => by simp [fieldsErrors]; intro hf; cases hf
  | _ :: _, [], _ => by simp [fieldsErrors]; intro hf; cases hf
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

/-- The checker finds no error in a type declaration exactly when it is valid and its
type can be written. -/
theorem typeErrors_eq_nil_iff (file : File) (w : List String) (t : TypeDecl) :
    typeErrors file w t = [] ↔ ValidTypeDecl file t ∧ t.name.text ∈ w := by
  unfold typeErrors ValidTypeDecl
  simp only [List.append_eq_nil_iff, Option.toList_eq_nil_iff, typeNameError?_eq_none_iff]
  rw [← bodyErrors_eq_nil_iff]
  cases hb : bodyErrors file t with
  | nil => simp
  | cons e es => simp

/-- Over declarations, the checker finds no error exactly when it finds none among
the types, and none among the values, each walked on its own. -/
theorem checkDecls_eq_nil_iff (file : File) (w : List String) :
    ∀ (types values : List (String × Position)) (decls : List Decl),
      checkDecls file w types values decls = [] ↔
        walk (·.name) (typeErrors file w) .T4 "declaration" types
            (decls.filterMap fun | .type t => some t | .value _ => none) = [] ∧
          walk (·.name) (valueErrors file) .V2 "declaration" values
            (decls.filterMap fun | .value v => some v | .type _ => none) = []
  | _, _, [] => by simp [checkDecls, walk]
  | types, values, .type t :: decls => by
    simp only [checkDecls, List.filterMap_cons, walk, List.append_eq_nil_iff,
      checkDecls_eq_nil_iff file w _ values decls, and_assoc]
  | types, values, .value v :: decls => by
    simp only [checkDecls, List.filterMap_cons, walk, List.append_eq_nil_iff,
      checkDecls_eq_nil_iff file w types _ decls, and_assoc, and_left_comm]

-- #region check-eq-nil-iff
/-- The checker accepts a file exactly when it is valid: it reports no error for a
valid file, and at least one for every file that is not. -/
theorem check_eq_nil_iff (file : File) : check file = [] ↔ Valid file := by
  unfold check Valid
  rw [checkDecls_eq_nil_iff, walk_eq_nil_iff, walk_eq_nil_iff]
  simp only [File.types, File.values, typeErrors_eq_nil_iff, valueErrors_eq_nil_iff,
    mem_writable_iff, List.not_mem_nil, false_implies, implies_true, and_true]
  constructor
  · rintro ⟨⟨hts, hnt⟩, hvs, hnv⟩
    exact ⟨fun t ht => (hts t ht).1, fun t ht => (hts t ht).2, hnt, hvs, hnv⟩
  · rintro ⟨hts, hw, hnt, hvs, hnv⟩
    exact ⟨⟨fun t ht => ⟨hts t ht, hw t ht⟩, hnt⟩, hvs, hnv⟩
-- #endregion check-eq-nil-iff
-- #endregion check-correct

end Buttermilk
