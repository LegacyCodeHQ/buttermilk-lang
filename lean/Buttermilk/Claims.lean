import Buttermilk.Determinism
import Buttermilk.VerificationCheck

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

/-- What one side of a claim is: an integer, or any other value. -/
inductive ClaimValue
  | int (n : Int)
  | other (r : Result)
  deriving DecidableEq, Repr

/-- A result as a side of a claim: a number is its integer. -/
def ClaimValue.ofResult : Result → ClaimValue
  | .number n => .int n
  | r => .other r

/-- How long the evaluator may run the function, or a call in a claim. -/
def claimFuel : Nat := 10000

/-- One side of a claim, in an environment that binds the parameters and `result`.
Arithmetic is mathematical. A call runs as it runs anywhere. A name that nothing
binds is a tag. -/
def claimValue (file : File) (env : List (String × Result)) : Value → Option ClaimValue
  | .number text _ => text.toInt?.map .int
  | .path head parts =>
    match env.lookup head.text with
    | some r => (r.project parts).map .ofResult
    | none => if parts.isEmpty then some (.other (.tag head.text [])) else none
  | .binary op left right =>
    match claimValue file env left, claimValue file env right with
    | some (.int a), some (.int b) =>
      match op.op with
      | .plus => some (.int (a + b))
      | .minus => some (.int (a - b))
      | .times => some (.int (a * b))
      | .divide => (integerQuotient a b).map .int
      | _ => none
    | _, _ => none
  | .call fn args => (evalSourceValue file true claimFuel env (.call fn args) "").map .ofResult
  | _ => none

/-- Whether two sides compare as the claim says: integers in any order, other
values only as equal or not. -/
def compareClaim (comparison : Comparison) : ClaimValue → ClaimValue → Bool
  | .int a, .int b =>
    match comparison with
    | .gt => decide (a > b) | .ge => decide (a ≥ b) | .lt => decide (a < b)
    | .le => decide (a ≤ b) | .eq => decide (a = b) | .ne => decide (a ≠ b)
  | .other a, .other b =>
    match comparison with
    | .eq => decide (a = b) | .ne => decide (a ≠ b) | _ => false
  | _, _ => false

/-- Whether a claim holds in an environment: both sides have values, and they
compare as it says. -/
def claimTrue (file : File) (env : List (String × Result)) (c : Claim) : Bool :=
  match claimValue file env c.left, claimValue file env c.right with
  | some a, some b => compareClaim c.comparison a b
  | _, _ => false

/-- Every value of a type, when there are finitely many: each number in a type's
range, or each tag of a type whose choices have no parts. -/
def domainOf (file : File) (type : String) : Option (List Result) :=
  match file.typeNamed? type with
  | some t =>
    match t.body, t.limits with
    | .stored r, some (lo, hi) =>
      if r.text == "int" || r.text == "long" then
        some ((List.range (hi.text.toInt! - lo.text.toInt!).toNat).map fun (i : Nat) => Result.number (lo.text.toInt! + Int.ofNat i))
      else none
    | .choices cs, _ =>
      if cs.all (·.parts.isEmpty) then some (cs.map fun c => .tag c.tag.text []) else none
    | _, _ => none
  | none => none

/-- Every value a type's result can have is in its domain. -/
theorem domainOf_complete {file : File} {type : String} {r : Result} {d : List Result}
    (shape : HasShape file r type) (hd : domainOf file type = some d) : r ∈ d := by
  unfold domainOf at hd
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
        simp only [TypeDecl.admits, hl, Bool.and_eq_true, decide_eq_true_eq] at ha
        refine List.mem_map.mpr ⟨(n - lo.text.toInt!).toNat, ?_, ?_⟩
        · simp only [List.mem_range]; omega
        · simp only [Result.number.injEq, Int.ofNat_eq_natCast]
          rw [Int.toNat_of_nonneg (by omega)]
          omega
      · cases hd
  | text hn hb hs =>
    rw [hn] at hd
    simp only [hb] at hd
    split at hd <;> (try split at hd) <;> simp_all
  | parts hn hb => rw [hn] at hd; simp [hb] at hd
  | @tag tag fields _ t cs c hn hb hc hp =>
    rw [hn] at hd
    simp only [hb] at hd
    split at hd
    · rename_i allEmpty
      cases hd
      have mem := List.mem_of_find?_eq_some hc
      have named : c.tag.text = tag := by simpa using List.find?_some hc
      have empty : c.parts = [] := by
        simpa using (List.all_eq_true.mp allEmpty) c mem
      rw [empty] at hp
      cases hp
      exact List.mem_map.mpr ⟨c, mem, by rw [named]⟩
    · cases hd
  | range found =>
    simp only [File.rangeItem?] at found
    cases ht : file.typeNamed? type with
    | none => simp [ht] at found
    | some t =>
      rw [ht] at hd found
      split at found <;> simp_all
  | list hn hb => rw [hn] at hd; simp [hb] at hd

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
  c.fields.isNone && c.sumField.isNone && c.parameter.isNone && c.addend.isNone

/-- Whether arguments meet the function's requirements. -/
def requirementsHold (f : FnDecl) (args : List Result) : Bool :=
  (f.params.zip args).all fun (p, a) =>
    (f.pre.filter (·.subject.text == p.name.text)).all fun c =>
      match a with
      | .number n => holdsB c n
      | _ => false

/-- The function, run on arguments, gives a result on which the claim holds. -/
def holdsOn (file : File) (f : FnDecl) (c : Claim) (args : List Result) : Bool :=
  match evalSourceBody file true claimFuel (bindParams f.params args) f.steps f.returnValue f.result.text with
  | some r => claimTrue file (("result", r) :: bindParams f.params args) c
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

/-- Every bare name a side reads is a parameter, `result`, or a tag of the type it
is compared with. -/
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
  | .number .. => true
  | _ => false

def claimOutcome (file : File) (f : FnDecl) (c : Claim) : Outcome :=
  let bad := fun (why : String) => Outcome.failed {
    id := ErrorId.K5, position := c.keyword, found := Found.text "ensures"
    message := s!"cannot prove this guarantee of `{f.name.text}`: {why}"
    fix := "check the guarantee and the function, or narrow its inputs" }
  if !(claimNamesOK file f (claimSideType file f c.right) c.left &&
      claimNamesOK file f (claimSideType file f c.left) c.right) then .failed {
    id := .K2, position := c.keyword, found := .text "ensures"
    message := s!"this guarantee of `{f.name.text}` reads a name that is no parameter, no `result`, and no choice of what it is compared with"
    fix := "compare parameters, `result`, numbers and calls with names or numbers as their values" }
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
          | some r => bad s!"for {argsText f args} the result is {r.show}, where it does not hold"
          | none => bad s!"for {argsText f args} the function does not finish"

/-- The errors of every claim of every function. -/
def claimErrors (file : File) : List Error :=
  file.fns.flatMap fun f => f.claims.filterMap fun c => (claimOutcome file f c).error?

/-- A checked claim holds for every result the function can give on arguments of
its parameters' shapes that meet its requirements. -/
theorem claimOutcome_sound {file : File} (hv : Valid file) {f : FnDecl} {c : Claim}
    (ok : (claimOutcome file f c).error? = none) {args : List Result}
    (shapes : ShapeArgs file args f.params) (meets : requirementsHold f args = true) {r : Result}
    (he : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    claimTrue file (("result", r) :: bindParams f.params args) c = true := by
  unfold claimOutcome at ok
  dsimp only at ok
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
          · split at ok <;> simp [Outcome.error?] at ok

end Buttermilk.Verification
