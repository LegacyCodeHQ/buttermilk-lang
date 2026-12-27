import Buttermilk.ClaimValue
import Buttermilk.Relations
import Buttermilk.Precondition
import Buttermilk.Determinism
import Buttermilk.VerificationCheck
import Buttermilk.TaggedClaim
import Buttermilk.OrderingClaim
import Buttermilk.GuardedIdentity
import Buttermilk.RelationalReturns
import Buttermilk.EveryItem
import Buttermilk.ReturnedItems
import Buttermilk.WhenClaim
import Buttermilk.ChoiceClaim
import Buttermilk.ChoiceOrderFold
import Buttermilk.KeyedUniquenessClaim
import Buttermilk.PairwiseClaim
import Buttermilk.KeyedDisjointClaim
import Buttermilk.RankedListDrain
import Buttermilk.RankedRecordDrain
import Buttermilk.ProjectedCallClaim
import Buttermilk.PairedReportClaim
import Buttermilk.RetainedRowsClaim
import Buttermilk.StickyFold
import Buttermilk.Effects

/-!
# Guarantees written as expressions

A claim compares two expressions (notebook: reference/verification, Contracts as
expressions). This module gives a claim its meaning and proves one by running the
function on every input, when each parameter takes finitely many values.

The proof rests on two facts. Every value a parameter can have is among the
values the check runs (`domainOf_complete`). And the evaluator's result is the
program's only result (`body_deterministic_of_valid`). So a claim that holds on
every run holds for the function.
-/

namespace Buttermilk.Verification

/-- An accepted, unconditional claim comparing two numeric names supplies
the corresponding comparison to a caller's result binding. -/
theorem numericClaimComparison {file : File} {env : Env} {claim : Claim}
    {subject input : Name} {op : Comparison} {x y : Int}
    (plain : claim.given = none)
    (comparison : claim.holds = .compare (.path subject []) op (.path input []))
    (left : env.lookup subject.text = some (.number x))
    (right : env.lookup input.text = some (.number y))
    (checked : expressionTrue file env claim = true) :
    Relations.compare op x y = true := by
  cases op <;>
    simpa [expressionTrue, plain, comparison, conditionValue, claimValue, left, right,
      Result.project, ClaimValue.ofResult, compareClaim, Relations.compare, RelationalGuards.compare] using checked

private theorem shiftedClauseValue {file : File} {env : Env} {result : Result}
    {base : Value} {shift : RelationalOffsets.Offset} {y k : Int}
    (baseValue : claimValue file (("result", result) :: env) base = some (.int y))
    (amount : shift.read env = some k)
    (operator : ∀ (sub : Bool) (op : OpSym) (value : Value), shift = .term sub op value →
      (op.op = .minus ∧ sub = true) ∨ (op.op = .plus ∧ sub = false)) :
    claimValue file (("result", result) :: env) (shift.apply base) = some (.int (y + k)) := by
  cases written : shift with
  | none =>
    simp [written, RelationalOffsets.Offset.read] at amount
    simpa [RelationalOffsets.Offset.apply, ← amount] using baseValue
  | term sub op value =>
    have offsetValue {n} (known : RelationalOffsets.readTerm env value = some n) :
        claimValue file (("result", result) :: env) value = some (.int n) := by
      rcases RelationalOffsets.readTerm_details known with
        ⟨text, pos, rfl, digits⟩ | ⟨name, rfl, distinct, lookup⟩
      · simp [claimValue, digits]
      · simp [claimValue, List.lookup_cons, beq_eq_false_iff_ne.mpr distinct, lookup,
          ClaimValue.ofResult, Result.project]
    obtain ⟨operation, signed⟩ | ⟨operation, signed⟩ := operator _ _ _ written
    all_goals
      cases digits : RelationalOffsets.readTerm env value with
      | none => simp [written, RelationalOffsets.Offset.read, digits] at amount
      | some n =>
        simp [written, RelationalOffsets.Offset.read, digits, signed] at amount
        simp [RelationalOffsets.Offset.apply, claimValue, baseValue, offsetValue digits,
          operation, ← amount, Int.sub_eq_add_neg]

/-- An arithmetic claim in the helper's environment entails the ordinary
comparison that is exported to callers. -/
theorem selectedClaim_holds {file : File} {checked : Relations.ClaimCheck} {f : FnDecl} {c : Claim}
    {fact : Predicate} {env : Env} {x y : Int} {input : Name} {r root : Result}
    (selected : Relations.selectedClaim file checked f c = some fact)
    (models : Models (contractScope file f) env)
    (inputName : fact.parameter = some input) (distinct : input.text ≠ "result")
    (part : r.project fact.subjectPath = some (.number x))
    (found : env.lookup input.text = some root)
    (projected : root.project (fact.field.toList ++ fact.fieldTail) = some (.number y))
    (truth : expressionTrue file (("result", r) :: env) c = true) :
    Relations.holds (("result", r) :: env) fact = true := by
  obtain ⟨head, parts, shift, bounds, cmp, given, shape, subject, _, parameter, path, known, consequence, operator⟩ :=
    Relations.selectedClaim_details selected
  rw [inputName] at parameter
  cases parameter
  obtain ⟨delta, read, lo, hi⟩ := RelationalOffsets.Offset.bounds_sound models known
  have lookup := beq_eq_false_iff_ne.mpr distinct
  have baseValue : claimValue file (("result", r) :: env) (.path input parts) = some (.int y) := by
    simp [claimValue, List.lookup_cons, lookup, found, ← path, projected, ClaimValue.ofResult]
  have shifted := shiftedClauseValue baseValue read operator
  have actual : Relations.compare cmp x (y + delta) = true := by
    cases cmp <;> simpa [expressionTrue, given, shape, conditionValue, shifted, claimValue, subject,
      List.lookup_cons, part, ClaimValue.ofResult, compareClaim, Relations.compare,
      RelationalGuards.compare] using truth
  have comparison := RelationalOffsets.exportOrder_sound consequence lo hi actual
  simpa [Relations.holds, subject, part, inputName, List.lookup_cons, lookup, found, projected] using comparison

/-- A tag guard selects a payload before projecting it. Other conditions
retain the ordinary expression semantics. -/
def comparisonTrue (file : File) (f : FnDecl) (env : Env) (c : Claim) : Bool :=
  match taggedRule? f c, env with
  | some q, ("result", r) :: args => q.holds args r
  | _, _ => expressionTrue file env c

/-- The items of the list a path leads to. -/
def eachItems (env : Env) : Value → Option (List Result)
  | .path head parts =>
    match (env.lookup head.text).bind (·.project parts) with
    | some (.list items) => some items
    | _ => none
  | _ => none

/-- Whether a guarantee holds in an environment. One written `for` each item of a list
holds when it does with the item's name bound to every item. -/
def claimTrue (file : File) (f : FnDecl) (env : Env) (c : Claim) : Bool :=
  match c.each with
  | none => comparisonTrue file f env c
  | some each =>
    match eachItems env each.collection with
    | some items => items.all fun item => ChoiceOrderFold.itemTrue file f ((each.item.text, item) :: env) c
    | none => false

/-- How deep a parameter's type may nest types inside it before the check stops. -/
def domainDepth : Nat := 8

mutual
/-- Every value of a type, when there are finitely many: each number in a type's
range, each tag with every value of its choice's parts, or every record of its
parts' values. `fuel` bounds how deep types nest, so a type that holds itself has
none. -/
def domainAt (file : File) : Nat → String → Option (List Result)
  | 0, _ => none
  | fuel + 1, type =>
    match file.typeNamed? type with
    | some t =>
      match t.body, t.limits with
      | .stored r, some (lo, hi) =>
        if r.text == "int" || r.text == "long" then
          some ((List.range (hi.text.toInt! - lo.text.toInt!).toNat).map fun (i : Nat) =>
            Result.number (lo.text.toInt! + Int.ofNat i))
        else none
      | .choices cs, _ => choicesDomain file fuel cs
      | .parts ps, _ => (partsDomain file fuel ps).map (·.map .parts)
      | _, _ => none
    | none => none
termination_by fuel _ => (fuel, 0, 0)

/-- Every tag of these choices, with every value of its parts. -/
def choicesDomain (file : File) (fuel : Nat) : List ChoiceDecl → Option (List Result)
  | [] => some []
  | c :: cs =>
    match partsDomain file fuel c.parts, choicesDomain file fuel cs with
    | some fs, some rest => some (fs.map (.tag c.tag.text ·) ++ rest)
    | _, _ => none
termination_by cs => (fuel, 2, cs.length)

/-- Every list of values for these parts, named and in order. -/
def partsDomain (file : File) (fuel : Nat) : List PartDecl → Option (List (List (String × Result)))
  | [] => some [[]]
  | p :: ps =>
    match domainAt file fuel p.type.text, partsDomain file fuel ps with
    | some d, some rest => some (d.flatMap fun a => rest.map ((p.name.text, a) :: ·))
    | _, _ => none
termination_by ps => (fuel, 1, ps.length)
end

/-- Every value of a type, when there are finitely many. -/
def domainOf (file : File) (type : String) : Option (List Result) := domainAt file domainDepth type

mutual
/-- Every value with a type's shape is in its domain. -/
theorem domainAt_complete {file : File} : ∀ {fuel : Nat} {type : String} {r : Result} {d : List Result},
    HasShape file r type → domainAt file fuel type = some d → r ∈ d
  | 0, _, _, _, _, hd => by simp [domainAt] at hd
  | fuel + 1, type, r, d, shape, hd => by
    unfold domainAt at hd
    cases shape with
    | @number n _ t rep hn hb ha =>
      rw [hn] at hd
      simp only [hb] at hd
      cases hl : t.limits with
      | none => simp [hl] at hd
      | some ends =>
        obtain ⟨lo, hi⟩ := ends
        simp only [hl] at hd
        split at hd
        · cases hd
          have ha := storedNumberAdmitted_declared ha
          simp only [TypeDecl.admits, hl, Bool.and_eq_true, decide_eq_true_eq] at ha
          refine List.mem_map.mpr ⟨(n - lo.text.toInt!).toNat, ?_, ?_⟩
          · simp only [List.mem_range]; omega
          · simp only [Result.number.injEq, Int.ofNat_eq_natCast]
            rw [Int.toNat_of_nonneg (by omega)]
            omega
        · cases hd
    | decimal hn hb hs | text hn hb hs =>
      rw [hn] at hd
      simp only [hb] at hd
      split at hd <;> (try split at hd) <;> simp_all
    | @parts fields _ t ps hn hb hp =>
      rw [hn] at hd
      simp only [hb] at hd
      cases hpd : partsDomain file fuel ps with
      | none => simp [hpd] at hd
      | some D =>
        simp only [hpd, Option.map_some, Option.some.injEq] at hd
        subst hd
        exact List.mem_map.mpr ⟨fields, partsDomain_complete hp hpd, rfl⟩
    | @tag tag fields _ t cs c hn hb hc hp =>
      rw [hn] at hd
      simp only [hb] at hd
      have named : c.tag.text = tag := by simpa using List.find?_some hc
      exact choicesDomain_complete (List.mem_of_find?_eq_some hc) named hp hd
    | range found =>
      simp only [File.rangeItem?] at found
      cases ht : file.typeNamed? type with
      | none => simp [ht] at found
      | some t =>
        rw [ht] at hd found
        split at found <;> simp_all
    | list hn hb => rw [hn] at hd; simp [hb] at hd
termination_by fuel _ _ _ _ _ => (fuel, 0, 0)

/-- A tag of one of these choices, with parts of its shape, is in their domain. -/
theorem choicesDomain_complete {file : File} {fuel : Nat} :
    ∀ {cs : List ChoiceDecl} {c : ChoiceDecl} {tag : String} {fields : List (String × Result)}
      {D : List Result},
    c ∈ cs → c.tag.text = tag → ShapeParts file fields c.parts → choicesDomain file fuel cs = some D →
    Result.tag tag fields ∈ D
  | [], _, _, _, _, mem, _, _, _ => by cases mem
  | head :: rest, c, tag, fields, D, mem, named, hp, hd => by
    unfold choicesDomain at hd
    cases hf : partsDomain file fuel head.parts with
    | none => simp [hf] at hd
    | some fs =>
      cases hr : choicesDomain file fuel rest with
      | none => simp [hf, hr] at hd
      | some others =>
        simp only [hf, hr, Option.some.injEq] at hd
        subst hd
        rcases List.mem_cons.mp mem with same | later
        · subst same
          exact List.mem_append_left _ (List.mem_map.mpr ⟨fields, partsDomain_complete hp hf, by rw [named]⟩)
        · exact List.mem_append_right _ (choicesDomain_complete later named hp hr)
termination_by cs => (fuel, 2, cs.length)

/-- Parts of the parts' shapes are in their domain. -/
theorem partsDomain_complete {file : File} {fuel : Nat} :
    ∀ {ps : List PartDecl} {fields : List (String × Result)} {D : List (List (String × Result))},
    ShapeParts file fields ps → partsDomain file fuel ps = some D → fields ∈ D
  | [], _, _, .nil, hd => by simp [partsDomain] at hd; subst hd; simp
  | p :: ps, _, D, .cons named shape rest, hd => by
    unfold partsDomain at hd
    cases hd₁ : domainAt file fuel p.type.text with
    | none => simp [hd₁] at hd
    | some d =>
      cases hr : partsDomain file fuel ps with
      | none => simp [hd₁, hr] at hd
      | some others =>
        simp only [hd₁, hr, Option.some.injEq] at hd
        subst hd
        subst named
        exact List.mem_flatMap.mpr ⟨_, domainAt_complete shape hd₁, List.mem_map.mpr ⟨_, partsDomain_complete rest hr, rfl⟩⟩
termination_by ps => (fuel, 1, ps.length)
end

/-- Every value with a type's shape is in its domain. -/
theorem domainOf_complete {file : File} {type : String} {r : Result} {d : List Result}
    (shape : HasShape file r type) (hd : domainOf file type = some d) : r ∈ d :=
  domainAt_complete shape hd

/-- Each value is in the list in its place. -/
inductive AllIn : List Result → List (List Result) → Prop
  | nil : AllIn [] []
  | cons {a : Result} {as : List Result} {d : List Result} {ds : List (List Result)} :
      a ∈ d → AllIn as ds → AllIn (a :: as) (d :: ds)

/-- Every combination of one value from each list, in order. -/
def product : List (List Result) → List (List Result)
  | [] => [[]]
  | d :: ds => d.flatMap fun a => (product ds).map (a :: ·)

theorem mem_product : ∀ {ds : List (List Result)} {args : List Result},
    AllIn args ds → args ∈ product ds
  | [], [], .nil => by simp [product]
  | _ :: _, _ :: _, .cons here rest => by
    simp only [product, List.mem_flatMap, List.mem_map]
    exact ⟨_, here, _, mem_product rest, rfl⟩

/-- Arguments of their parameters' shapes are each in their parameter's domain. -/
theorem args_in_domains {file : File} :
    ∀ {params : List ParamDecl} {args : List Result} {ds : List (List Result)},
    ShapeArgs file args params → params.mapM (fun p => domainOf file p.type.text) = some ds →
    AllIn args ds
  | [], [], ds, .nil, h => by simp at h; subst h; exact .nil
  | p :: ps, a :: as, ds, .cons shape rest, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨d, hd, ds', hds', rfl⟩ := h
    exact .cons (domainOf_complete shape hd) (args_in_domains rest hds')

/-- A requirement checked on a number. -/
def holdsB (c : Predicate) (x : Int) : Bool :=
  let n := threshold c
  match c.comparison with
  | .gt => decide (n < x) | .ge => decide (n ≤ x) | .lt => decide (x < n)
  | .le => decide (x ≤ n) | .eq => decide (x = n) | .ne => decide (x ≠ n)

theorem holdsB_iff (c : Predicate) (x : Int) : holdsB c x = true ↔ Holds c x := by
  cases h : c.comparison <;> simp [holdsB, Holds, h]

/-- A requirement a run can check: a bound on one parameter's number. -/
def plainRequirement (c : Predicate) : Bool :=
  c.fields.isNone && c.sumField.isNone && c.parameter.isNone && c.addend.isNone && c.field.isNone

/-- Whether arguments meet the function's requirements. -/
def requirementsHold (f : FnDecl) (args : List Result) : Bool :=
  f.relations.all (Relations.holds (bindParams f.params args)) &&
  (f.params.zip args).all fun (p, a) =>
    (f.pre.filter (·.subject.text == p.name.text)).all fun c =>
      match a with
      | .number n => holdsB c n
      | _ => false

/-- The function, run on arguments, gives a result on which the claim holds. -/
def holdsOn (file : File) (f : FnDecl) (c : Claim) (args : List Result) : Bool :=
  match evalSourceBody file true claimFuel (bindParams f.params args) f.steps f.returnValue f.result.text with
  | some r => comparisonTrue file f (("result", r) :: bindParams f.params args) c
  | none => false

/-- The most inputs a claim is checked on one by one. -/
def maxInputs : Nat := 100000

/-- The arguments, written as a call. -/
def argsText (f : FnDecl) (args : List Result) : String :=
  ", ".intercalate ((f.params.zip args).map fun (p, a) => s!"{p.name.text} = {a.show}")

/-- The type a side of a claim has, when it names one: a parameter or `result` and
the parts it follows, or a call's result. -/
def claimSideType (file : File) (f : FnDecl) : Value → Option String
  | .path head parts =>
    let start := if head.text == "result" then some f.result.text
      else (f.params.find? (·.name.text == head.text)).map (·.type.text)
    start.bind (followParts file · parts)
  | .call fn _ => (file.fnNamed? fn.text).map (·.result.text)
  | _ => none

/-- The parts a tag or a record of a type has, each with its type. -/
def partTypesOf (file : File) (type : Option String) (tag : Option String) : List (String × String) :=
  match type, tag with
  | some t, some name =>
    match choiceOf? file t name with
    | some c => c.parts.map fun p => (p.name.text, p.type.text)
    | none => []
  | some t, none =>
    match file.typeNamed? t with
    | some { body := .parts ps, .. } => ps.map fun p => (p.name.text, p.type.text)
    | _ => []
  | none, _ => []

/-- Whether a value names a choice that has parts alone. A whole side may, `result == late`; a
part written inside a value may not, since it is compared with all it holds. -/
private def namesPartsAlone (file : File) (f : FnDecl) (type : String) : Value → Bool
  | .path head [] =>
    !(head.text == "result" || f.params.any (·.name.text == head.text)) &&
      (choiceOf? file type head.text).any (!·.parts.isEmpty)
  | _ => false

mutual
/-- Every bare name a side reads is a parameter, `result`, or a tag of the type it
is compared with; a tag or a record written with parts is one of that type, and
so is each of its parts. -/
def claimNamesOK (file : File) (f : FnDecl) (other : Option String) : Value → Bool
  | .path head [] =>
    head.text == "result" || f.params.any (·.name.text == head.text) ||
      other.any (fun t => (choiceOf? file t head.text).isSome)
  | .path head _ => head.text == "result" || f.params.any (·.name.text == head.text)
  | .binary _ left right => claimNamesOK file f none left && claimNamesOK file f none right
  | .call _ args => args.all fun
    | .path head _ => head.text == "result" || f.params.any (·.name.text == head.text)
    | .number .. => true
    | _ => false
  | .decimal .. | .number .. | .text .. => true
  | .tag tag fields =>
    other.any (fun t => (choiceOf? file t tag.text).isSome) &&
      claimFieldsOK file f (partTypesOf file other (some tag.text)) fields
  | .parts fields _ => other.isSome && claimFieldsOK file f (partTypesOf file other none) fields
  | .list [] _ => other.any (fun type => (file.listItem? type).isSome)
  | _ => false
termination_by v => sizeOf v

/-- Each part is a declared part, in order, and its value reads only names its
type allows. -/
def claimFieldsOK (file : File) (f : FnDecl) (types : List (String × String)) : List (Name × Value) → Bool
  | [] => types.isEmpty
  | (name, v) :: rest =>
    match types with
    | (part, type) :: more => name.text == part && !namesPartsAlone file f type v && claimNamesOK file f (some type) v &&
      claimFieldsOK file f more rest
    | [] => false
termination_by fields => sizeOf fields
end

/-- Every name in each comparison of a claim is one it may read, and sides whose types
are known and not numbers have the same type. -/
def claimComparisonsOK (file : File) (f : FnDecl) (c : Claim) : Bool :=
  (c.holds.comparisons ++ (c.given.map (·.comparisons)).getD []).all fun (l, _, r) =>
    claimNamesOK file f (claimSideType file f r) l && claimNamesOK file f (claimSideType file f l) r &&
      match claimSideType file f l, claimSideType file f r with
      | some a, some b => a == b || (intBacked file a && intBacked file b)
      | _, _ => true

/-- The values a function's body gives as its result where it writes them: its
return value, and through each `match` arm and `if` branch, the value that ends it.
A call's result is no value the body writes. -/
def writtenResults : Nat → Value → List Value
  | 0, _ => []
  | fuel + 1, .matchValue _ _ arms _ => arms.flatMap fun a => writtenResults fuel a.result
  | fuel + 1, .ifValue _ _ _ _ yes no _ => writtenResults fuel yes.result ++ writtenResults fuel no.result
  | _ + 1, v => [v]

/-- A value written without parameters or `result`: a literal, a tag, or a tag or a
record whose parts are such values. -/
def fixedValueAt (f : FnDecl) : Nat → Value → Bool
  | 0, _ => false
  | _ + 1, .decimal .. | _ + 1, .number .. | _ + 1, .text .. => true
  | _ + 1, .path head [] => head.text != "result" && !f.params.any (·.name.text == head.text)
  | fuel + 1, .tag _ fields => fields.all fun (_, v) => fixedValueAt f fuel v
  | fuel + 1, .parts fields _ => fields.all fun (_, v) => fixedValueAt f fuel v
  | _ + 1, _ => false

/-- A value written without parameters or `result`, nested at most 64 deep. -/
def fixedValue (f : FnDecl) (v : Value) : Bool := fixedValueAt f 64 v

/-- The fixed values a claim says `result` equals: `result == notify`. -/
def claimedResults (f : FnDecl) (c : Claim) : List Value :=
  c.holds.comparisons.filterMap fun
    | (.path head [], .eq, v) => if head.text == "result" && fixedValue f v then some v else none
    | (v, .eq, .path head []) => if head.text == "result" && fixedValue f v then some v else none
    | _ => none

/-- A conditional guarantee that `result` equals a value the body writes as its
result restates the body: the condition copies the way to it (K7). -/
def restatedResult? (file : File) (f : FnDecl) (c : Claim) : Option Value :=
  if c.given.isNone then none else
  let written := (writtenResults 64 f.returnValue).filter (fixedValue f) |>.filterMap
    fun v => (claimValue file [] v).map (·.toResult)
  let tags := (writtenResults 64 f.returnValue).filterMap fun
    | .tag tag _ => some tag.text
    | _ => none
  (claimedResults f c).find? fun v =>
    (match v with
    | .path head [] => tags.contains head.text
    | _ => false) ||
    match claimValue file [] v with
    | some a => written.contains a.toResult
    | none => false

private def counterexample (file : File) (env : Env) (c : Claim) : Bool :=
  c.given.all (fun guard => conditionValue file env guard == some true) &&
    conditionValue file env c.holds == some false

/-- A reported counterexample has a true guard and a false comparison. -/
theorem counterexample_evidence {file : File} {env : Env} {c : Claim}
    (reported : counterexample file env c = true) :
    (∀ guard ∈ c.given, conditionValue file env guard = some true) ∧
    conditionValue file env c.holds = some false := by
  simpa [counterexample, Option.all_eq_true] using reported

private def finiteOutcome (file : File) (f : FnDecl) (c : Claim) : Outcome :=
  let bad := fun (why : String) => Outcome.failed {
    id := ErrorId.K5, position := c.keyword, found := Found.text "ensures"
    message := s!"cannot prove this guarantee of `{f.name.text}`: {why}"
    fix := "check the guarantee and the function, or narrow its inputs" }
  if !claimComparisonsOK file f c then .failed {
    id := .K2, position := c.keyword, found := .text "ensures"
    message := s!"this guarantee of `{f.name.text}` reads a name that is no parameter, no `result`, and no choice of what it is compared with"
    fix := "compare parameters, `result`, numbers and calls with names or numbers as their values" }
  else if let some v := restatedResult? file f c then .failed {
    id := .K7, position := c.keyword, found := .text "ensures"
    message := s!"this guarantee of `{f.name.text}` restates its body: the body itself returns `{((claimValue file [] v).map (·.toResult.show)).getD "it"}`, so the condition only copies the way there"
    fix := "state a rule the body does not spell out, such as one that holds across the functions it calls, or drop the guarantee: the body is its own specification" }
  else if f.entry then bad "an entry point carries no guarantee"
  else if !f.pre.all plainRequirement then
    bad "a requirement it has is not a bound on one parameter, which the check runs"
  else
    match f.params.mapM (fun p => domainOf file p.type.text) with
    | none =>
      bad "a parameter takes too many values to run the function on each; give it a type with a range or with choices"
    | some ds =>
      let count := (ds.map List.length).foldl (· * ·) 1
      if maxInputs < count then
        bad s!"its parameters take {count} values together, more than the {maxInputs} the check runs"
      else
        match (product ds).find? (fun args => requirementsHold f args && !holdsOn file f c args) with
        | none => .proved { lo := none, hi := none }
        | some args =>
          match evalSourceBody file true claimFuel (bindParams f.params args) f.steps f.returnValue f.result.text with
          | some r =>
            if counterexample file (("result", r) :: bindParams f.params args) c then .failed {
              id := .K5, position := c.keyword, found := Found.text "ensures"
              message := s!"counterexample to the guarantee of `{f.name.text}`: for {argsText f args} the result is {r.show}"
              fix := "check the returned value against the guarantee for this input" }
            else bad s!"for {argsText f args} the result is {r.show}, but the comparison or guard could not be evaluated"
          | none => bad s!"for {argsText f args} evaluation produced no result within the verifier’s limit"

private def guardedFieldEvidence (file : File) (f : FnDecl) : Option Evidence :=
  match estimateGuardedLongField file f with
  | .known b => some b.evidence
  | _ => none

private theorem guardedFieldEvidence_sound {file : File} {f : FnDecl} {e : Evidence}
    {args : List Result} {x : Int} (listOK : ListOK file)
    (known : guardedFieldEvidence file f = some e) (shapes : ShapeArgs file args f.params)
    (ev : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text (.number x)) :
    e.contains x := by
  unfold guardedFieldEvidence at known
  split at known <;> try contradiction
  rename_i b estimated
  cases known
  obtain ⟨y, same, lo, hi⟩ := estimateGuardedLongField_sound listOK shapes estimated ev
  cases same
  exact Bounds.evidence_contains lo hi

private def numericClaimFieldEvidence (file : File) (f : FnDecl) : Option Evidence :=
  (returnedProjectionEvidence file f).orElse fun _ => guardedFieldEvidence file f

private theorem numericClaimFieldEvidence_sound {file : File} {f : FnDecl} {e : Evidence}
    {args : List Result} {x : Int} (listOK : ListOK file)
    (known : numericClaimFieldEvidence file f = some e) (shapes : ShapeArgs file args f.params)
    (ev : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text (.number x)) :
    e.contains x := by
  cases projected : returnedProjectionEvidence file f with
  | none => exact guardedFieldEvidence_sound listOK (by simpa [numericClaimFieldEvidence, projected] using known) shapes ev
  | some bound =>
    simp [numericClaimFieldEvidence, projected] at known
    subst bound
    exact returnedProjectionEvidence_sound listOK projected shapes ev

private def guardedFieldOverflow (file : File) (f : FnDecl) (c : Claim) : Option Error :=
  match c.given, c.holds with
  | none, .compare (.path subject []) _ (.number ..) =>
    if subject.text == "result" then
      match estimateGuardedLongField file f with
      | .overflow op rep => some {
          id := .K6, position := op.position, found := .text op.op.symbol
          message := s!"`{op.op.symbol}` in `{f.name.text}` may exceed the range of `{rep}`"
          fix := "restrict the inputs or change the arithmetic" }
      | _ => none
    else none
  | _, _ => none

/-- A numeric comparison of the result can use a bound on the returned field. -/
private def projectionClaimEvidence (file : File) (f : FnDecl) (c : Claim) : Option Evidence :=
  match c.given, c.holds with
  | none, .compare (.path subject []) cmp (.number literal pos) =>
    if subject.text == "result" && literal.toInt?.isSome && intBacked file f.result.text then
      (numericClaimFieldEvidence file f).filter fun e =>
        e.proves { subject, comparison := cmp, literal, position := pos }
    else none
  | _, _ => none

private theorem projectionClaimEvidence_sound {file : File} {f : FnDecl} {c : Claim} {e : Evidence}
    {args : List Result} {r : Result} (listOK : ListOK file)
    (known : projectionClaimEvidence file f c = some e) (shapes : ShapeArgs file args f.params)
    (shape : HasShape file r f.result.text)
    (ev : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    expressionTrue file (("result", r) :: bindParams f.params args) c = true := by
  unfold projectionClaimEvidence at known
  split at known <;> try contradiction
  rename_i subject cmp literal pos given holds
  split at known <;> try contradiction
  rename_i selected
  simp only [Bool.and_eq_true, beq_iff_eq] at selected
  obtain ⟨⟨subjectName, parsed⟩, numeric⟩ := selected
  obtain ⟨x, rfl⟩ := integerShape numeric shape
  cases evidence : numericClaimFieldEvidence file f with
  | none => simp [evidence] at known
  | some bound =>
    simp [evidence, Option.filter] at known
    obtain ⟨proved, rfl⟩ := known
    have holdsNumber := Evidence.proves_sound proved (numericClaimFieldEvidence_sound listOK evidence shapes ev)
    cases digits : literal.toInt? with
    | none => simp [digits] at parsed
    | some n =>
      have literalNumber : literal.toInt! = n := by
        have slice : literal.toSlice.toInt? = some n := digits
        simp [String.toInt!, String.Slice.toInt!, slice]
      simp only [expressionTrue, given, holds, conditionValue, claimValue, subjectName,
        List.lookup_cons, beq_self_eq_true, Result.project, Option.map_some, ClaimValue.ofResult, digits]
      cases cmp <;> simpa [compareClaim, Holds, threshold, offset, literalNumber] using holdsNumber

private def orderingProves (file : File) (f : FnDecl) (c : Claim) : Bool :=
  (OrderingClaim.rule? f c).any fun q => q.valid file f && q.proves file f

private theorem claimPathRead {params : List ParamDecl} {args : List Result} {head : Name}
    {parts : List Name} {root r : Result}
    (found : (bindParams params args).lookup head.text = some root)
    (read : root.project parts = some r) :
    (OrderingClaim.path head parts).read (bindParams params args) = some r := by
  simp only [RelationalGuards.Path.read, OrderingClaim.path, found, Option.bind_some]
  rwa [projectNames (b := parts) (by simp [RelationalGuards.Path.names, Function.comp_def])]

private theorem tagGuardValue {file : File} {f : FnDecl} {guard : OrderingClaim.TagGuard}
    {args : List Result} {result : Result} (listOK : ListOK file) (inputs : ShapeArgs file args f.params)
    (valid : guard.valid file f = true) (headName : guard.head.text ≠ "result")
    (tagName : guard.tag.text ≠ "result") (unbound : f.params.any (·.name.text == guard.tag.text) = false) :
    ∃ truth, conditionValue file (("result", result) :: bindParams f.params args) guard.condition = some truth ∧
      (truth = true → guard.holds (bindParams f.params args)) := by
  unfold OrderingClaim.TagGuard.valid OrderingClaim.inputType at valid
  cases found : f.params.find? (·.name.text == guard.head.text) <;> simp [found] at valid
  rename_i param
  obtain ⟨root, lookup, shape⟩ := shapedParameter inputs found
  cases follow : followParts file param.type.text guard.parts <;> simp [follow] at valid
  obtain ⟨value, read, valueShape⟩ := project_shape file listOK guard.parts root _ _ shape follow
  obtain ⟨tag, fields, rfl⟩ := resultChoice (Option.isSome_of_any valid) valueShape
  have absent := absentInput guard.tag.text f.params args unbound
  refine ⟨decide (Result.tag tag fields = .tag guard.tag.text []), ?_, ?_⟩
  · simp [OrderingClaim.TagGuard.condition, conditionValue, claimValue, headName, tagName, lookup, read, absent,
      List.lookup_cons, beq_eq_false_iff_ne.mpr, ClaimValue.ofResult, compareClaim]
    exact EachCondition.fieldsNone valid valueShape
  · intro same
    have equal := of_decide_eq_true same
    exact ⟨[], equal ▸ claimPathRead lookup read⟩

private theorem numericGuardValue {file : File} {f : FnDecl} {q : OrderingClaim.Rule}
    {args : List Result} {result : Result} (listOK : ListOK file) (inputs : ShapeArgs file args f.params)
    (valid : q.valid file f = true) (leftName : q.left.text ≠ "result") (rightName : q.right.text ≠ "result") :
    ∃ truth, conditionValue file (("result", result) :: bindParams f.params args) q.condition = some truth ∧
      (truth = true → q.holds (bindParams f.params args)) := by
  simp only [OrderingClaim.Rule.valid, Bool.and_eq_true] at valid
  obtain ⟨left, a, leftLookup, leftProject⟩ := OrderingClaim.inputNumber listOK inputs valid.1.1.1
  obtain ⟨right, b, rightLookup, rightProject⟩ := OrderingClaim.inputNumber listOK inputs valid.1.1.2
  refine ⟨RelationalGuards.compare q.order a b, ?_, ?_⟩
  · cases order : q.order <;> simp [OrderingClaim.Rule.condition, order, conditionValue, claimValue,
      leftName, rightName, leftLookup, rightLookup, leftProject, rightProject, List.lookup_cons,
      beq_eq_false_iff_ne.mpr, ClaimValue.ofResult, compareClaim, RelationalGuards.compare]
  · intro holds
    exact ⟨a, b, claimPathRead leftLookup leftProject, claimPathRead rightLookup rightProject, holds⟩

private theorem numericConditionsValue {file : File} {f : FnDecl} {q : OrderingClaim.GuardedRule}
    {args : List Result} {result : Result} (listOK : ListOK file) (inputs : ShapeArgs file args f.params)
    (valid : q.numeric.valid file f = true) (leftName : q.numeric.left.text ≠ "result")
    (rightName : q.numeric.right.text ≠ "result") (second : q.second.all (·.valid file f) = true)
    (names : ∀ other ∈ q.second, other.left.text ≠ "result" ∧ other.right.text ≠ "result") :
    ∃ truth, conditionValue file (("result", result) :: bindParams f.params args) q.orderCondition = some truth ∧
      (truth = true → q.numeric.holds (bindParams f.params args) ∧
        ∀ other ∈ q.second, other.holds (bindParams f.params args)) := by
  obtain ⟨first, firstValue, firstSound⟩ := numericGuardValue (result := result) listOK inputs valid leftName rightName
  cases present : q.second with
  | none =>
    refine ⟨first, by simpa [OrderingClaim.GuardedRule.orderCondition, present] using firstValue, ?_⟩
    exact fun selected => ⟨firstSound selected, by simp⟩
  | some other =>
    obtain ⟨left, right⟩ := names other (by simp [present])
    obtain ⟨later, laterValue, laterSound⟩ := numericGuardValue (result := result) listOK inputs
      (by simpa [present] using second) left right
    refine ⟨first && later, ?_, ?_⟩
    · simp [OrderingClaim.GuardedRule.orderCondition, present, conditionValue, firstValue, laterValue]
    · intro selected
      simp only [Bool.and_eq_true] at selected
      obtain ⟨one, two⟩ := selected
      refine ⟨firstSound one, ?_⟩
      intro choice member
      simp at member
      subst choice
      exact laterSound two

private theorem conditionWithTag {file : File} {q : OrderingClaim.GuardedRule} {env : Env}
    {numeric checked : Bool} (order : conditionValue file env q.orderCondition = some numeric)
    (tag : (q.tag.map (conditionValue file env ∘ OrderingClaim.TagGuard.condition)).getD (some true) = some checked) :
    conditionValue file env q.condition = some (numeric && checked) := by
  cases present : q.tag with
  | none => simp [present] at tag; subst checked; simpa [OrderingClaim.GuardedRule.condition, present] using order
  | some choice =>
    have selected : conditionValue file env choice.condition = some checked := by simpa [present] using tag
    cases first : q.tagFirst <;> simp [OrderingClaim.GuardedRule.condition, present, first, conditionValue, order, selected, Bool.and_comm]

private theorem orderingProves_sound {file : File} {f : FnDecl} {c : Claim} {args : List Result} {r : Result}
    (listOK : ListOK file) (checked : orderingProves file f c = true)
    (inputs : ShapeArgs file args f.params) (shape : HasShape file r f.result.text)
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    expressionTrue file (("result", r) :: bindParams f.params args) c = true := by
  unfold orderingProves at checked
  cases known : OrderingClaim.rule? f c <;> simp [known] at checked
  rename_i q
  obtain ⟨given, ⟨result, goal, resultName⟩, leftName, rightName, excludedName, tagNames, secondNames⟩ := OrderingClaim.rule?_details known
  obtain ⟨typed, proved⟩ := checked
  simp only [OrderingClaim.GuardedRule.valid, Bool.and_eq_true] at typed
  obtain ⟨⟨numericType, tagType⟩, secondType⟩ := typed
  have resultType := numericType
  simp only [OrderingClaim.Rule.valid, Bool.and_eq_true] at resultType
  obtain ⟨⟨_, absent⟩, declared⟩ := resultType
  obtain ⟨tag, fields, rfl⟩ := resultChoice (Option.isSome_of_any declared) shape
  have notBound := absentInput q.numeric.excluded.text f.params args (by simpa using absent)
  obtain ⟨numericTruth, numericValue, numericSound⟩ := numericConditionsValue (result := .tag tag fields)
    listOK inputs numericType leftName rightName secondType secondNames
  have goalValue : conditionValue file (("result", .tag tag fields) :: bindParams f.params args) c.holds =
      some (decide (Result.tag tag fields ≠ .tag q.numeric.excluded.text [])) := by
    simp [goal, resultName, conditionValue, claimValue, excludedName, notBound, List.lookup_cons,
      beq_eq_false_iff_ne.mpr, Result.project, ClaimValue.ofResult, compareClaim]
    exact fun more same => more (EachCondition.fieldsNone declared shape same)
  have tagValue : ∃ truth,
      (q.tag.map (conditionValue file (("result", .tag tag fields) :: bindParams f.params args) ∘
        OrderingClaim.TagGuard.condition)).getD (some true) = some truth ∧
      (truth = true → ∀ choice ∈ q.tag, choice.holds (bindParams f.params args)) := by
    cases present : q.tag with
    | none => exact ⟨true, rfl, by simp⟩
    | some guard =>
      obtain ⟨head, label, unbound⟩ := tagNames guard (by simp [present])
      obtain ⟨truth, read, sound⟩ := tagGuardValue (result := .tag tag fields) listOK inputs
        (by simpa [present] using tagType) head label unbound
      refine ⟨truth, by simpa [present] using read, ?_⟩
      intro isTrue choice member
      simp at member
      subst choice
      exact sound isTrue
  obtain ⟨tagTruth, readTag, validTag⟩ := tagValue
  have givenValue := conditionWithTag numericValue readTag
  cases numericTruth <;> cases tagTruth
  all_goals try solve | simp [expressionTrue, given, givenValue, goalValue]
  obtain ⟨numeric, second⟩ := numericSound rfl
  have excluded := OrderingClaim.GuardedRule.proves_sound proved inputs numeric second (validTag rfl) run
  simp [expressionTrue, given, givenValue, goalValue, excluded]

private def guardedIdentityProves (file : File) (f : FnDecl) (c : Claim) : Bool :=
  (GuardedIdentity.rule? c).any fun q => q.valid file f && q.proves file f

private theorem guardedIdentityProves_sound {file : File} {f : FnDecl} {c : Claim} {args : List Result} {r : Result}
    (listOK : ListOK file) (checked : guardedIdentityProves file f c = true)
    (inputs : ShapeArgs file args f.params) (shape : HasShape file r f.result.text)
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    expressionTrue file (("result", r) :: bindParams f.params args) c = true := by
  unfold guardedIdentityProves at checked
  cases selected : GuardedIdentity.rule? c <;> simp [selected] at checked
  rename_i q
  obtain ⟨given, holds⟩ := GuardedIdentity.rule_details selected
  obtain ⟨typed, proved⟩ := checked
  simp only [GuardedIdentity.Rule.valid, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at typed
  obtain ⟨⟨⟨⟨⟨⟨⟨resultName, inputName⟩, leftName⟩, rightName⟩, inputType⟩, record⟩, firstType⟩, secondType⟩ := typed
  obtain ⟨left, a, leftLookup, leftProject⟩ := GuardedIdentity.inputText listOK inputs firstType
  obtain ⟨right, b, rightLookup, rightProject⟩ := GuardedIdentity.inputText listOK inputs secondType
  unfold OrderingClaim.inputType at inputType
  cases found : f.params.find? (·.name.text == q.input.text) <;> simp [found, followParts] at inputType
  obtain ⟨root, bound, original⟩ := shapedParameter inputs found
  obtain ⟨originalFields, rfl⟩ := GuardedIdentity.recordShape record (inputType ▸ original)
  obtain ⟨fields, rfl⟩ := GuardedIdentity.recordShape record shape
  have checkedGuard :
      conditionValue file (("result", .parts fields) :: bindParams f.params args) q.given =
        some (decide (a ≠ b)) := by
    simp [GuardedIdentity.Rule.given, conditionValue, claimValue, leftName, rightName, leftLookup, rightLookup,
      leftProject, rightProject, List.lookup_cons, ClaimValue.ofResult, compareClaim, beq_eq_false_iff_ne.mpr]
  have checkedResult :
      conditionValue file (("result", .parts fields) :: bindParams f.params args) q.holds =
        some (decide (Result.parts fields = Result.parts originalFields)) := by
    simp [GuardedIdentity.Rule.holds, conditionValue, claimValue, resultName, inputName, bound, Result.project,
      List.lookup_cons, ClaimValue.ofResult, compareClaim, beq_eq_false_iff_ne.mpr]
  by_cases different : a ≠ b
  · have same := GuardedIdentity.Rule.proves_sound proved bound (claimPathRead leftLookup leftProject)
      (claimPathRead rightLookup rightProject) different run
    simp [expressionTrue, given, holds, checkedGuard, checkedResult, different]
    exact Result.parts.inj same
  · simp [expressionTrue, given, holds, checkedGuard, checkedResult, different]

/-- The type of the items of the list a guarantee goes over: one a parameter holds, or the
one that is returned. -/
private def eachType (file : File) (f : FnDecl) (root : Name) (parts : List Name) : Option String :=
  if root.text == "result" then (if parts.isEmpty then file.listItem? f.result.text else none)
  else EveryItem.itemType file f root parts

/-- A guarantee `for` each item names its items with a name of its own, goes over a list
a parameter holds or the one returned, and reads names it may. -/
def eachNamesOK (file : File) (f : FnDecl) (c : Claim) : Bool :=
  c.each.all fun each =>
    match each.collection with
    | .path root parts =>
      each.item.text != "result" && !f.params.any (·.name.text == each.item.text) &&
        (eachType file f root parts).any fun type =>
          claimComparisonsOK file { f with params := ⟨each.item, ⟨type, each.item.position⟩⟩ :: f.params } c
    | _ => false

/-- Why a guarantee for every item is refused when the proof of one does not accept it. -/
private def eachError (file : File) (f : FnDecl) (c : Claim) : Error :=
  let returned := match c.each with
    | some ⟨_, .path root _⟩ => root.text == "result"
    | _ => false
  if eachNamesOK file f c then {
    id := .K5, position := c.keyword, found := .text "ensures"
    message := s!"cannot prove this guarantee of `{f.name.text}` for every item"
    fix := if returned then
      "start from an empty list or one that has the guarantee, and have each item added to it meet the guarantee"
    else "go over the whole list, and have each turn's result meet the guarantee for its own item and keep what it was given, or call a function that guarantees it" ++
      if c.given.isSome then "; an item may be skipped only where a branch shows its condition false" else "" }
  else {
    id := .K2, position := c.keyword, found := .text "ensures"
    message := s!"this guarantee of `{f.name.text}` needs a list a parameter holds or the list it returns, a new name for its items, and names it may read"
    fix := "write it as `ensures result >= row.day for row in rows`, where `rows` is a parameter, or `for row in result`" }

/-- A guarded payload can be verified structurally, including unbounded lists. -/
def claimOutcome (file : File) (f : FnDecl) (c : Claim) : Outcome :=
  if c.each.isSome then .failed (eachError file f c) else
  match taggedRule? f c with
  | none =>
    if orderingProves file f c then .proved { lo := none, hi := none } else
    if guardedIdentityProves file f c then .proved { lo := none, hi := none } else
    match projectionClaimEvidence file f c with
    | some e => .proved e
    | none =>
      match guardedFieldOverflow file f c with
      | some error => .failed error
      | none =>
        if keptFold? file f c then .proved { lo := none, hi := none }
        else if keptFoldShape f c then .failed {
          id := .K9, position := c.keyword, found := .text "ensures"
          message := s!"cannot prove that the fold in `{f.name.text}` keeps the tag its guarantee names"
          fix := "start the fold from the guarded parameter and return the accumulator or that tag from every branch of its body" }
        else finiteOutcome file f c
  | some q =>
    if f.entry || !q.valid file f then .failed {
      id := .K2, position := c.keyword, found := .text "ensures"
      message := s!"invalid payload guarantee for `{q.tag.text}` in `{f.name.text}`"
      fix := "use a pure helper and a field of the selected tag with a matching parameter or choice" }
    else if q.proves file f (decisions f.returnValue + 1) &&
        (writtenResults (decisions f.returnValue + 1) f.returnValue).any (fun
          | .tag name _ => name.text == q.tag.text
          | _ => false) then .proved { lo := none, hi := none }
    else .failed {
      id := .K5, position := c.keyword, found := .text "ensures"
      message := s!"cannot prove the payload guarantee for `{q.tag.text}` in `{f.name.text}`"
      fix := "return the selected tag and copy the parameter or literal choice on every matching path" }

private def itemsProved (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (c : Claim) : Bool :=
  eachNamesOK file f c && (EveryItem.proves file claims f c || ReturnedItems.proves file claims f c || ChoiceClaim.provesEach file claims f c ||
    ChoiceOrderFold.proves file claims f c)

/-- A guarantee about the choice returned that does not restate the body (K7). -/
private def choiceProved (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (c : Claim) : Bool :=
  (restatedResult? file f c).isNone && ChoiceClaim.proves file claims f c

/-- Each use of a helper's relational return proof decreases the available depth. -/
private def returnClaimAt (file : File) : Nat → Relations.ClaimCheck
  | 0 => fun f c => (claimOutcome file f c).error?.isNone
  | depth + 1 => fun f c =>
    if c.each.isSome then itemsProved file (returnClaimAt file depth) f c
    else (claimOutcome file f c).error?.isNone ||
      ((taggedRule? f c).isNone && (RelationalReturns.proves file (returnClaimAt file depth) f c ||
        claimComparisonsOK file f c && (EveryItem.proves file (returnClaimAt file depth) f c ||
          WhenClaim.proves file (returnClaimAt file depth) f c || choiceProved file (returnClaimAt file depth) f c)))

def returnRelationProved (file : File) (f : FnDecl) (c : Claim) : Bool :=
  if RetainedRowsClaim.proves file f c then true
  else if (taggedRule? f c).isNone && PairedReportClaim.proves file f c then true
  else if (taggedRule? f c).isNone && ProjectedCallClaim.proves file f c then true
  else if (taggedRule? f c).isNone && RankedRecordDrain.proves file f c then true
  else if (taggedRule? f c).isNone && RankedListDrain.proves file f c then true
  else if (taggedRule? f c).isNone && KeyedDisjointClaim.proves file f c then true
  else if (taggedRule? f c).isNone && PairwiseClaim.proves file f c then true
  else if (taggedRule? f c).isNone && KeyedUniquenessClaim.proves file (returnClaimAt file file.fns.length) f c then true
  else if c.each.isSome then itemsProved file (returnClaimAt file file.fns.length) f c
  else if (taggedRule? f c).isNone && claimComparisonsOK file f c && EveryItem.proves file (returnClaimAt file file.fns.length) f c then true
  else if (taggedRule? f c).isNone && claimComparisonsOK file f c && choiceProved file (returnClaimAt file file.fns.length) f c then true
  else if c.given.isSome then (taggedRule? f c).isNone && claimComparisonsOK file f c && WhenClaim.proves file (returnClaimAt file file.fns.length) f c
  else (taggedRule? f c).isNone && RelationalReturns.proves file (returnClaimAt file file.fns.length) f c

/-- The relational proof uses admitted inputs, models comparisons from checked callees, and
takes a call that a guarantee compares with, or that its condition reads, to have an answer. -/
def RelationalReturnInputs (file : File) (f : FnDecl) (c : Claim) (args : List Result) : Prop :=
  returnRelationProved file f c = true →
    ArgsAdmitted file f f.params args ∧ FieldArgsAdmitted file f (bindParams f.params args) ∧
      Relations.CalleeComparisons file (returnClaimAt file file.fns.length) ∧
        EveryItem.CalleeItems file (returnClaimAt file file.fns.length) ∧
        ReturnedItems.CalleeReturns file (returnClaimAt file file.fns.length) ∧
        ChoiceClaim.CalleeChoices file (returnClaimAt file file.fns.length) ∧
        ChoiceClaim.CalleeEachChoices file (returnClaimAt file file.fns.length) ∧
        ∀ r, SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r →
          EveryItem.Answers file f c args r ∧ PairwiseClaim.Answers file f c args r ∧
            KeyedDisjointClaim.Answers file f c args r ∧ RankedListDrain.Answers file f c args r ∧
            RankedRecordDrain.Answers file f c args r ∧ ProjectedCallClaim.Answers file f c args r ∧
            RetainedRowsClaim.Answers file f c args r ∧ PairedReportClaim.Answers file f c args r

theorem returnRelationProved_sound {file : File} {f : FnDecl} {c : Claim} {args : List Result} {r : Result}
    (listOK : ListOK file) (nsd : NoStoredDefinedOps file) (checked : returnRelationProved file f c = true)
    (shapes : ShapeArgs file args f.params) (meets : requirementsHold f args = true) (shape : HasShape file r f.result.text)
    (inputs : RelationalReturnInputs file f c args)
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    claimTrue file f (("result", r) :: bindParams f.params args) c = true := by
  obtain ⟨admitted, fields, contracts, callees, returns, choices, eachChoice, allAnswers⟩ := inputs checked
  have answers := fun result evaluated => (allAnswers result evaluated).1
  have helpers : RelationalReturns.BindingModels file (Relations.bindingFacts file (returnClaimAt file file.fns.length)) := by
    intro ctx env n t v result models ev c member _
    exact Relations.bindingFacts_sound models.guards contracts ev member
  have models : (RelationalReturns.inputs file f).Models (bindParams f.params args) := by
    refine ⟨contractScope_sound admitted, paramRecords_sound fields, parameterGuards_sound shapes, ?_, ?_⟩
    · simp [RelationalReturns.inputs, paramRecords, RelationalGuards.Models, RelationalGuards.AliasModels]
    · intro pred mem _
      simp only [requirementsHold, Bool.and_eq_true, List.all_eq_true] at meets
      exact meets.1 pred mem
  by_cases retained : RetainedRowsClaim.proves file f c = true
  · obtain ⟨item, root, parts, rows, written, rootName, list, holds⟩ :=
      RetainedRowsClaim.proves_sound listOK nsd shapes retained (allAnswers r run).2.2.2.2.2.2.1 run
    have read : eachItems (("result", r) :: bindParams f.params args) (.path root parts) = some rows := by
      simp [eachItems, List.lookup_cons, beq_eq_false_iff_ne.mpr rootName, list]
    simp only [claimTrue, written, read, List.all_eq_true]
    exact fun row member => ChoiceOrderFold.itemTrue_of_expression (holds row member)
  by_cases checkedReport : ((taggedRule? f c).isNone && PairedReportClaim.proves file f c) = true
  ·
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at checkedReport
    obtain ⟨single, holds⟩ := PairedReportClaim.proves_sound listOK nsd shapes
      checkedReport.2 (allAnswers r run).2.2.2.2.2.2.2 run
    simpa [claimTrue, single, comparisonTrue, checkedReport.1] using holds
  unfold returnRelationProved at checked
  rw [if_neg retained, if_neg checkedReport] at checked
  split at checked
  · rename_i checkedCall
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at checkedCall
    obtain ⟨single, holds⟩ := ProjectedCallClaim.proves_sound nsd shapes
      checkedCall.2 (allAnswers r run).2.2.2.2.2.1 run
    simpa [claimTrue, single, comparisonTrue, checkedCall.1] using holds
  split at checked
  · rename_i checkedRecord
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at checkedRecord
    obtain ⟨single, holds⟩ := RankedRecordDrain.proves_sound listOK nsd shapes
      checkedRecord.2 (allAnswers r run).2.2.2.2.1 run
    simpa [claimTrue, single, comparisonTrue, checkedRecord.1] using holds
  split at checked
  · rename_i checkedDrain
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at checkedDrain
    obtain ⟨single, holds⟩ := RankedListDrain.proves_sound nsd shapes
      checkedDrain.2 (allAnswers r run).2.2.2.1 run
    simpa [claimTrue, single, comparisonTrue, checkedDrain.1] using holds
  split at checked
  · rename_i checkedDisjoint
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at checkedDisjoint
    obtain ⟨single, holds⟩ := KeyedDisjointClaim.proves_sound listOK nsd (allAnswers r run).2.2.1
      shapes shape checkedDisjoint.2 run
    simpa [claimTrue, single, comparisonTrue, checkedDisjoint.1] using holds
  split at checked
  · rename_i checkedPairwise
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at checkedPairwise
    obtain ⟨single, holds⟩ := PairwiseClaim.proves_sound listOK nsd (allAnswers r run).2.1
      shapes shape checkedPairwise.2 run
    simpa [claimTrue, single, comparisonTrue, checkedPairwise.1] using holds
  split at checked
  · rename_i checkedKeyed
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at checkedKeyed
    obtain ⟨single, holds⟩ := KeyedUniquenessClaim.proves_sound listOK nsd eachChoice
      shapes shape models checkedKeyed.2 run
    simpa [claimTrue, single, comparisonTrue, checkedKeyed.1] using holds
  split at checked
  · rename_i listed
    unfold itemsProved at checked
    simp only [Bool.and_eq_true, Bool.or_eq_true] at checked
    rcases checked.2 with ((proved | proved) | proved) | proved
    rotate_left
    · obtain ⟨each, root, items, written, isResult, rfl, holds⟩ :=
        ReturnedItems.proves_sound listOK nsd helpers contracts callees returns (answers r run) proved shapes shape models run
      have read : eachItems (("result", Result.list items) :: bindParams f.params args) (.path root []) = some items := by
        simp [eachItems, isResult, Result.project]
      simp only [claimTrue, written, read, List.all_eq_true]
      exact fun v member => ChoiceOrderFold.itemTrue_of_expression (holds v member)
    · obtain ⟨each, root, parts, items, written, rootName, list, holds⟩ :=
        ChoiceClaim.provesEach_sound listOK nsd helpers choices eachChoice (answers r run) proved shapes shape models run
      have read : eachItems (("result", r) :: bindParams f.params args) (.path root parts) = some items := by
        simp [eachItems, List.lookup_cons, beq_eq_false_iff_ne.mpr rootName, list]
      simp only [claimTrue, written, read, List.all_eq_true]
      exact fun v member => ChoiceOrderFold.itemTrue_of_expression (holds v member)
    · obtain ⟨each, root, parts, items, written, rootName, list, holds⟩ :=
        ChoiceOrderFold.proves_sound listOK nsd helpers (answers r run) proved shapes shape models run
      have read : eachItems (("result", r) :: bindParams f.params args) (.path root parts) = some items := by
        simp [eachItems, List.lookup_cons, beq_eq_false_iff_ne.mpr rootName, list]
      simp only [claimTrue, written, read, List.all_eq_true]
      exact holds
    obtain ⟨each, root, parts, items, written, rootName, list, holds⟩ :=
      EveryItem.proves_sound listOK nsd helpers contracts callees (answers r run) listed proved shapes
        shape models run
    have read : eachItems (("result", r) :: bindParams f.params args) (.path root parts) = some items := by
      simp [eachItems, List.lookup_cons, beq_eq_false_iff_ne.mpr rootName, list]
    simp only [claimTrue, written, read, List.all_eq_true]
    exact fun v member => ChoiceOrderFold.itemTrue_of_expression (holds v member)
  rename_i single
  simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at single
  simp only [claimTrue, single]
  split at checked
  · rename_i proved
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at proved
    simpa [comparisonTrue, proved.1.1] using
      EveryItem.proves_call_sound listOK nsd helpers contracts callees (answers r run) single proved.2 shapes shape models run
  split at checked
  · rename_i proved
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, choiceProved] at proved
    simpa [comparisonTrue, proved.1.1] using
      (ChoiceClaim.proves_sound listOK nsd (fun condition when => ((answers r run).1 condition when).1 single) helpers choices
        proved.2.2 shapes shape models run).2
  split at checked
  · rename_i conditional
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at checked
    simpa [comparisonTrue, checked.1.1] using
      (WhenClaim.proves_sound listOK nsd (fun condition when => ((answers r run).1 condition when).1 single) helpers checked.2 shapes shape models run).2
  simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, RelationalReturns.proves] at checked
  obtain ⟨plain, proved⟩ := checked
  cases selected : RelationalReturns.goalFor file f c with
  | none => simp [selected] at proved
  | some goal =>
    simp only [selected, Option.any_some] at proved
    obtain ⟨given, holds, subject, distinct, typed, opKind⟩ := RelationalReturns.goalFor_details selected
    obtain ⟨root, y, found, projected⟩ := OrderingClaim.inputNumber listOK shapes typed
    have read : goal.target.read (bindParams f.params args) = some (.number y) := by
      simp only [RelationalGuards.Path.read, RelationalReturns.Goal.target, found, Option.bind_some]
      rwa [projectNames (b := goal.parts) (by simp [RelationalGuards.Path.names, Function.comp_def])]
    obtain ⟨x, shift, selected, amount, shifted⟩ := RelationalReturns.provesBody_sound helpers models read proved run
    have different : (goal.right.text == "result") = false := beq_eq_false_iff_ne.mpr distinct
    let env := ("result", r) :: bindParams f.params args
    have base : claimValue file env (.path goal.right goal.parts) = some (.int y) := by
      simp [env, claimValue, List.lookup_cons, different, found, projected, ClaimValue.ofResult]
    have shiftedValue := shiftedClauseValue base amount opKind
    change comparisonTrue file f env c = true
    have leftValue : claimValue file env (.path goal.subject goal.selected) = some (.int x) := by
      simp [env, claimValue, subject, selected, ClaimValue.ofResult]
    cases cmp : goal.comparison <;>
      simpa [comparisonTrue, env, plain, expressionTrue, given, holds, conditionValue, leftValue, shiftedValue,
        compareClaim, Relations.compare, RelationalGuards.compare, cmp] using shifted

/-- A pure entry point can use the value verifier for a numeric comparison
with an input. Existing effect contracts always use the run verifier. -/
def usesEffectClaim (file : File) (f : FnDecl) (c : Claim) : Bool :=
  f.entry && ((Effects.contract file f c).isSome ||
    !(f.needs.isEmpty && c.each.isNone && (RelationalReturns.goalFor file f c).isSome))

def checkedClaim (file : File) (f : FnDecl) (c : Claim) : Outcome :=
  if usesEffectClaim file f c then Effects.outcome file f c
  else
    let ordinary := claimOutcome file f c
    if ordinary.error?.isSome && returnRelationProved file f c then .proved { lo := none, hi := none }
    else ordinary

/-- The errors of every claim of every function. -/
def claimErrors (file : File) : List Error :=
  file.fns.flatMap fun f => f.claims.filterMap fun c => (checkedClaim file f c).error?

/-- A bound parameter is one of the parameters, with that parameter's shape. -/
theorem lookup_bindParams_shape {file : File} {name : String} {a : Result} :
    ∀ {args : List Result} {params : List ParamDecl}, ShapeArgs file args params →
      (bindParams params args).lookup name = some a →
      ∃ p, params.find? (·.name.text == name) = some p ∧ HasShape file a p.type.text
  | _, _, .nil, found => by simp [bindParams] at found
  | _, p :: _, .cons first rest, found => by
    simp only [bindParams, List.lookup_cons] at found
    by_cases same : name = p.name.text
    · subst same
      simp only [beq_self_eq_true, Option.some.injEq] at found
      subst found
      exact ⟨p, by simp, first⟩
    · have h1 : (name == p.name.text) = false := beq_false_of_ne same
      have h2 : (p.name.text == name) = false := beq_false_of_ne (Ne.symm same)
      simp only [h1] at found
      obtain ⟨q, hq, shape⟩ := lookup_bindParams_shape rest found
      exact ⟨q, by simp only [List.find?_cons, h2, hq], shape⟩

/-- Only a parameter's name is bound. -/
theorem lookup_bindParams_param {name : String} {a : Result} :
    ∀ {params : List ParamDecl} {args : List Result},
      (bindParams params args).lookup name = some a → params.any (·.name.text == name) = true
  | [], _, found => by simp [bindParams] at found
  | _ :: _, [], found => by simp [bindParams] at found
  | p :: ps, _ :: rs, found => by
    simp only [bindParams, List.lookup_cons] at found
    by_cases same : name = p.name.text
    · subst same; simp [List.any_cons]
    · have h1 : (name == p.name.text) = false := beq_false_of_ne same
      simp only [h1] at found
      simp [List.any_cons, lookup_bindParams_param (params := ps) (args := rs) found]

private theorem any_some {α : Type} {o : Option α} {p : α → Bool} (h : o.any p = true) :
    ∃ x, o = some x ∧ p x = true := by
  cases o <;> simp_all

/-- A value of a type with choices is not a number. -/
theorem shape_of_choice_not_number {file : File} {type tag : String} {choice : ChoiceDecl}
    {r : Result} (hc : choiceOf? file type tag = some choice) (shape : HasShape file r type) :
    ClaimValue.ofResult r = .other r := by
  cases shape with
  | number found stored _ =>
    unfold choiceOf? at hc
    rw [found] at hc
    split at hc
    · rename_i heq; cases heq; cases stored
    · contradiction
  | _ => rfl

/-- Where K9 accepts a claim of `f`, the claim holds of a result that is the tag
whenever the fold starts with it. -/
theorem keptFold_claim_holds {file : File} {f : FnDecl} {c : Claim}
    (k : keptFold? file f c = true) {args : List Result} (shapes : ShapeArgs file args f.params)
    {r : Result} (shape : HasShape file r f.result.text)
    (ends : ∀ {item collection collectionType acc start body position tag},
      f.returnValue = .forValue item collection collectionType acc (.path start []) body position →
      f.steps = [] → (bindParams f.params args).lookup start.text = some (.tag tag []) →
      choiceOf? file f.result.text start.text = none → choiceOf? file f.result.text acc.text = none →
      (choiceOf? file f.result.text tag).isSome → body.steps.getD [] = [] →
      keeps acc.text tag keepsFuel body.result = true → r = .tag tag []) :
    comparisonTrue file f (("result", r) :: bindParams f.params args) c = true := by
  unfold keptFold? at k
  split at k
  case h_2 => contradiction
  rename_i item collection collectionType acc start body position res tag guarded tag' hr hh hg
  simp only [Bool.and_eq_true] at k
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, steps⟩, isResult⟩, sameStart⟩, sameTag⟩, tagNotResult⟩, startNotResult⟩,
    _⟩, tagNotParam⟩, paramOk⟩, tagOk⟩, startFree⟩, accFree⟩, bodySteps⟩, bodyKeeps⟩ := k
  have steps : f.steps = [] := List.isEmpty_iff.mp steps
  have isResult : res.text = "result" := beq_iff_eq.mp isResult
  have sameStart : guarded.text = start.text := beq_iff_eq.mp sameStart
  have sameTag : tag'.text = tag.text := beq_iff_eq.mp sameTag
  have tagNotResult : tag.text ≠ "result" := bne_iff_ne.mp tagNotResult
  have startNotResult : start.text ≠ "result" := bne_iff_ne.mp startNotResult
  have tagNotParam : f.params.any (·.name.text == tag.text) = false := by simpa using tagNotParam
  obtain ⟨param, paramFound, paramType⟩ := any_some paramOk
  have paramType : param.type.text = f.result.text := beq_iff_eq.mp paramType
  obtain ⟨choice, tagChoice, _⟩ := any_some tagOk
  have startFree : choiceOf? file f.result.text start.text = none := Option.isNone_iff_eq_none.mp startFree
  have accFree : choiceOf? file f.result.text acc.text = none := Option.isNone_iff_eq_none.mp accFree
  have bodySteps : body.steps.getD [] = [] := List.isEmpty_iff.mp bodySteps
  -- The guarded tag is the fold's only possible result once the fold starts with it.
  have tagSome : (choiceOf? file f.result.text tag.text).isSome := by simp [tagChoice]
  have tagUnbound : (bindParams f.params args).lookup tag.text = none := by
    cases found : (bindParams f.params args).lookup tag.text with
    | none => rfl
    | some _ => rw [lookup_bindParams_param found] at tagNotParam; contradiction
  have resultValue : ClaimValue.ofResult r = .other r := shape_of_choice_not_number tagChoice shape
  have holdsKnown : ∀ env, env = ("result", r) :: bindParams f.params args →
      claimValue file env (.path res []) = some (.other r) := by
    intro env henv; subst henv; simp [claimValue, isResult, Result.project, resultValue]
  have tagValue : claimValue file (("result", r) :: bindParams f.params args) (.path tag []) =
      some (.other (.tag tag.text [])) := by
    simp [claimValue, List.lookup_cons, beq_false_of_ne tagNotResult, tagUnbound]
  have hStart : List.lookup start.text (("result", r) :: bindParams f.params args) =
      (bindParams f.params args).lookup start.text := by
    simp [List.lookup_cons, beq_false_of_ne startNotResult]
  have hTag : List.lookup tag.text (("result", r) :: bindParams f.params args) = none := by
    simp [List.lookup_cons, beq_false_of_ne tagNotResult, tagUnbound]
  have taggedNone : taggedRule? f c = none := by
    simp [taggedRule?, hh, hg]
  simp only [comparisonTrue, taggedNone, expressionTrue, hg, hh, Option.map_some, conditionValue,
    holdsKnown _ rfl, tagValue]
  cases bound : (bindParams f.params args).lookup start.text with
  | none =>
    have differ : start.text ≠ tag.text := by
      intro same
      have named : param.name.text = start.text := by
        have h := List.find?_some paramFound
        simpa using h
      have present : f.params.any (·.name.text == tag.text) = true :=
        List.any_eq_true.mpr ⟨param, List.mem_of_find?_eq_some paramFound, by simp [named, same]⟩
      rw [present] at tagNotParam; contradiction
    simp [claimValue, sameStart, sameTag, hStart, hTag, bound, compareClaim, differ]
  | some a =>
    obtain ⟨p, hp, aShape⟩ := lookup_bindParams_shape shapes bound
    rw [paramFound] at hp; cases hp
    rw [paramType] at aShape
    have aValue : ClaimValue.ofResult a = .other a := shape_of_choice_not_number tagChoice aShape
    by_cases kept : a = .tag tag.text []
    · -- The fold starts with the tag, so it ends with it.
      have final := ends hr steps (kept ▸ bound) startFree accFree tagSome bodySteps bodyKeeps
      subst final
      simp [claimValue, sameStart, sameTag, hStart, hTag, bound, Result.project, compareClaim, kept, resultValue]
    · obtain ⟨name, fields, rfl⟩ := resultChoice tagSome aShape
      have apart : name ≠ tag.text := fun same =>
        kept (by rw [EachCondition.fieldsNone tagOk aShape same, same])
      simp [claimValue, sameStart, sameTag, hStart, hTag, bound, Result.project, ClaimValue.ofResult, compareClaim, apart]

/-- `keptFold_claim_holds` of the evaluation the checks reason about. -/
private theorem keptFold_claim_eval {file : File} {f : FnDecl} {c : Claim}
    (k : keptFold? file f c = true) {args : List Result} (shapes : ShapeArgs file args f.params)
    {r : Result} (shape : HasShape file r f.result.text)
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    comparisonTrue file f (("result", r) :: bindParams f.params args) c = true := by
  refine keptFold_claim_holds k shapes shape ?_
  intro _ _ _ _ _ _ _ _ returned steps bound startFree accFree tagSome bodySteps bodyKeeps
  rw [steps, returned] at run
  cases run with
  | ret value =>
    cases value with
    | forValue _ _ _ initial folded =>
      exact evalFold_keeps accFree tagSome bodySteps bodyKeeps folded (by
        cases initial with
        | tagAlone found => simp [found] at startFree
        | param _ found projected _ =>
          rw [bound] at found; cases found
          simp only [Result.project, Option.some.injEq] at projected
          exact projected.symm
        | value _ missing _ _ _ _ => rw [bound] at missing; contradiction)

/-- A checked claim holds for every result the function can give on arguments of
its parameters' shapes that meet its requirements. -/
theorem claimOutcome_sound {file : File} (hv : Valid file) {f : FnDecl} {c : Claim}
    (ok : (claimOutcome file f c).error? = none) {args : List Result}
    (shapes : ShapeArgs file args f.params) (meets : requirementsHold f args = true) {r : Result}
    (shape : HasShape file r f.result.text)
    (he : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    claimTrue file f (("result", r) :: bindParams f.params args) c = true := by
  unfold claimOutcome at ok
  split at ok
  · simp [Outcome.error?] at ok
  rename_i single
  simp only [Bool.not_eq_true, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at single
  simp only [claimTrue, single]
  split at ok
  case h_2 q selected =>
    split at ok
    · contradiction
    split at ok
    · rename_i checked
      simp only [Bool.and_eq_true] at checked
      simp only [comparisonTrue, selected]
      exact TaggedRule.proves_sound checked.1 shapes he
    · contradiction
  rename_i plain
  split at ok
  · rename_i ordering
    simp only [comparisonTrue, plain]
    exact orderingProves_sound (valid_listOK file hv) ordering shapes shape he
  split at ok
  · rename_i identity
    simp only [comparisonTrue, plain]
    exact guardedIdentityProves_sound (valid_listOK file hv) identity shapes shape he
  split at ok
  · rename_i e known
    simp only [comparisonTrue, plain]
    exact projectionClaimEvidence_sound (valid_listOK file hv) known shapes shape he
  split at ok
  · contradiction
  split at ok
  · rename_i kept
    exact keptFold_claim_eval kept shapes shape he
  split at ok
  · simp [Outcome.error?] at ok
  unfold finiteOutcome at ok
  dsimp only at ok
  split at ok
  · simp [Outcome.error?] at ok
  split at ok
  · simp [Outcome.error?] at ok
  split at ok
  · simp [Outcome.error?] at ok
  · split at ok
    · simp [Outcome.error?] at ok
    · split at ok
      · simp [Outcome.error?] at ok
      · rename_i ds hds
        split at ok
        · simp [Outcome.error?] at ok
        · split at ok
          · rename_i none_found
            have member := mem_product (args_in_domains shapes hds)
            have holds : holdsOn file f c args = true := by
              have := List.find?_eq_none.mp none_found args member
              simp only [meets, Bool.true_and, Bool.not_eq_eq_eq_not, Bool.not_true] at this
              simpa using this
            unfold holdsOn at holds
            split at holds
            · rename_i r₀ ran
              have he₀ := evalSourceBody_sound file true claimFuel _ _ _ _ _ ran
              rw [body_deterministic_of_valid hv he he₀]
              exact holds
            · cases holds
          · split at ok <;> try split at ok
            all_goals simp [Outcome.error?] at ok

end Buttermilk.Verification
