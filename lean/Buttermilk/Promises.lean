import Buttermilk.Valid
import Buttermilk.Error

/-!
# What platforms' operations promise and assume

A platform's operation may promise a condition that holds once it has run, read
through its platform's queries, its operations with a result: `promises
current(path) == showing(outcome)`. Buttermilk generates tests from each promise
and runs them against the implementation. It may also assume something of the
world that nothing can check, `assumes "…"`, which a reviewer verifies instead
(notebook: reference/promises).

A promise must be checkable: it reads only the operation's parameters, its
platform's queries, numbers, text and the choices of what a side is compared with
(C7), and it reads at least one query (C8), since a promise no query observes could
never be checked. An assumption says something (C9).
-/

namespace Buttermilk.Verification

/-- The platform's queries: its operations with a result, by name. -/
def queriesOf (c : ContractDecl) : List ContractOpDecl := c.ops.filter (·.result.text != "unit")

/-- The type a side of a promise has, when it names one: a parameter, a part of
one, or what a query answers. -/
def promiseSideType (file : File) (c : ContractDecl) (o : ContractOpDecl) : Value → Option String
  | .path head parts =>
    (o.params.find? (·.name.text == head.text)).bind fun p => followParts file p.type.text parts
  | .call fn _ => ((queriesOf c).find? (·.name.text == fn.text)).map (·.result.text)
  | _ => none

mutual
/-- What a side of a promise reads, when it may read it: `none` when it may, or the
name it may not. -/
def promiseReadError? (file : File) (c : ContractDecl) (o : ContractOpDecl) (other : Option String) :
    Value → Option String
  | .decimal .. | .number .. | .text .. => none
  | .path head [] =>
    if o.params.any (·.name.text == head.text) then none
    else if other.any (fun t => (choiceOf? file t head.text).isSome) then none
    else some head.text
  | .path head parts =>
    match o.params.find? (·.name.text == head.text) with
    | some p => if (followParts file p.type.text parts).isSome then none else some head.text
    | none => some head.text
  | .call fn args =>
    match (queriesOf c).find? (·.name.text == fn.text) with
    | none => some fn.text
    | some q =>
      if q.params.length != args.length then some fn.text
      else promiseArgsError? file c o args
  | .tag tag fields =>
    match other.bind (fun t => choiceOf? file t tag.text) with
    | none => some tag.text
    | some choice => promiseFieldsError? file c o (choice.parts.map (·.type.text)) fields
  | _ => some "this expression"
termination_by v => sizeOf v

/-- The first argument of a query a promise may not read. -/
def promiseArgsError? (file : File) (c : ContractDecl) (o : ContractOpDecl) : List Value → Option String
  | [] => none
  | a :: rest => (promiseReadError? file c o none a).orElse fun _ => promiseArgsError? file c o rest
termination_by args => sizeOf args

/-- The first part of a tag a promise may not read, each compared with its part's type. -/
def promiseFieldsError? (file : File) (c : ContractDecl) (o : ContractOpDecl) (types : List String) :
    List (Name × Value) → Option String
  | [] => none
  | (_, v) :: rest =>
    (promiseReadError? file c o types.head? v).orElse fun _ => promiseFieldsError? file c o types.tail rest
termination_by fields => sizeOf fields
end

/-- Whether a side reads one of the platform's queries. -/
def readsQuery (c : ContractDecl) : Value → Bool
  | .call fn _ => (queriesOf c).any (·.name.text == fn.text)
  | .tag _ fields => fields.attach.any fun ⟨(_, v), _⟩ => readsQuery c v
  | _ => false
termination_by v => sizeOf v
decreasing_by
  have := List.sizeOf_lt_of_mem ‹_›
  simp_all
  omega

/-- Whether a part of a tag a side writes has a value of another type than its part,
nested at most `fuel` deep. -/
def partMismatch (file : File) (c : ContractDecl) (o : ContractOpDecl) : Nat → Option String → Value → Bool
  | 0, _, _ => false
  | fuel + 1, other, .tag tag fields =>
    match other.bind (fun t => choiceOf? file t tag.text) with
    | none => false
    | some choice =>
      (fields.zip choice.parts).any fun ((_, v), part) =>
        (match promiseSideType file c o v with
          | some t => t != part.type.text && !(intBacked file t && intBacked file part.type.text)
          | none => false) ||
        partMismatch file c o fuel (some part.type.text) v
  | _ + 1, _, _ => false

/-- A promise's errors: a name it may not read, or two sides of different types (C7),
and no query read (C8). -/
def promiseErrors (file : File) (c : ContractDecl) (o : ContractOpDecl) (p : Promise) : List Error :=
  let name := s!"{c.name.text}.{o.name.text}"
  let comparisons := p.holds.comparisons
  let bad := comparisons.findSome? fun (l, _, r) =>
    (promiseReadError? file c o (promiseSideType file c o r) l).orElse fun _ =>
      promiseReadError? file c o (promiseSideType file c o l) r
  let mismatched := comparisons.any fun (l, _, r) =>
    (match promiseSideType file c o l, promiseSideType file c o r with
      | some a, some b => a != b && !(intBacked file a && intBacked file b)
      | _, _ => false) ||
    partMismatch file c o 8 (promiseSideType file c o r) l || partMismatch file c o 8 (promiseSideType file c o l) r
  match bad with
  | some what => [{
      id := .C7, position := p.keyword, found := .text "promises"
      message := s!"this promise of `{name}` reads `{what}`, which is no parameter of it, no query of `{c.name.text}`, and no choice of what it is compared with"
      fix := s!"compare what a query of `{c.name.text}` answers with the operation's parameters: `promises current(path) == showing(outcome)`" }]
  | none =>
    if mismatched then [{
      id := .C7, position := p.keyword, found := .text "promises"
      message := s!"this promise of `{name}` compares values of two types"
      fix := "compare a value with one of its own type" }]
    else if !(comparisons.any fun (l, _, r) => readsQuery c l || readsQuery c r) then [{
      id := .C8, position := p.keyword, found := .text "promises"
      message := s!"this promise of `{name}` reads none of `{c.name.text}`'s queries, so nothing could ever check it"
      fix := s!"compare what a query of `{c.name.text}` answers after `{o.name.text}`, or write it as `assumes \"…\"` for a reviewer" }]
    else []

/-- An assumption's errors: it says something (C9). -/
def assumptionErrors (c : ContractDecl) (o : ContractOpDecl) (a : Assumption) : List Error :=
  if a.text.trimAscii.isEmpty then [{
    id := .C9, position := a.keyword, found := .text "assumes"
    message := s!"this assumption of `{c.name.text}.{o.name.text}` says nothing"
    fix := "say what the implementation relies on: `assumes \"the system replaces a notification with the same identifier\"`" }]
  else []

/-- The errors of every promise and assumption of every platform's operation. -/
def platformPromiseErrors (file : File) : List Error :=
  file.contracts.flatMap fun c => c.ops.flatMap fun o =>
    o.promises.flatMap (promiseErrors file c o) ++ o.assumes.flatMap (assumptionErrors c o)

end Buttermilk.Verification
