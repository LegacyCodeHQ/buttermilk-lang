import Buttermilk.IR
import Buttermilk.LongRepresentation

/-!
# Matching a lease across targets

The model observes TypeScript's tag or Go and Java's case type as a lease
choice. The held case carries the ID and expiry. In-range fields survive
encoding as signed words. The IR then selects the same arm and projects the same fields.
-/

namespace Buttermilk

/-- The two target cases, parameterized by their integer representation. -/
inductive LeaseChoice (word : Type) where
  | noLease
  | held (id expiresAt : word)

namespace LeaseChoice

/-- Encode the fields of a lease as Go or Java signed words. -/
def toSignedWords : LeaseChoice Int → LeaseChoice Int64
  | .noLease => .noLease
  | .held id expiresAt => .held (Int64.ofInt id) (Int64.ofInt expiresAt)

/-- Observe the case discriminator and named fields of a target lease. -/
def observe (decode : word → Int) : LeaseChoice word → Result
  | .noLease => .tag "noLease" []
  | .held id expiresAt => .tag "held" [("id", .number (decode id)), ("expiresAt", .number (decode expiresAt))]

theorem noLease_observation :
    (noLease : LeaseChoice Int).toSignedWords.observe Int64.toInt = noLease.observe (fun n : Int => n) :=
  rfl

/-- For the held case, both numeric fields and the case itself survive target
encoding. TypeScript's bigint observation is the integer identity. -/
theorem held_observation {id expiresAt : Int}
    (idFits : InSignedLong id) (expiryFits : InSignedLong expiresAt) :
    (held id expiresAt).toSignedWords.observe Int64.toInt = (held id expiresAt).observe (fun n => n) := by
  simp [toSignedWords, observe, int64_represents_long idFits, int64_represents_long expiryFits]

end LeaseChoice

/-- The IR runs the arm corresponding to the observed target case. The
selected arm alone evaluates and supplies the value for the remaining steps. -/
theorem lease_match_preserved {word : Type} (decode : word → Int) (lease : LeaseChoice word)
    {p : IR.Program} {env : List (String × Result)}
    {name type : String} {at_ : IR.At} {subject returnValue : IR.Expr}
    {missing held : List IR.Step × IR.Expr} {steps : List IR.Step} {result : Result}
    (subjectValue : IR.EvalIR p env subject (lease.observe decode)) :
    IR.EvalBodyIR p env
        (.select name type at_ subject [("noLease", missing), ("held", held)] :: steps)
        returnValue result ↔
      let arm := match lease with
        | .noLease => missing
        | .held .. => held
      ∃ value, IR.EvalBodyIR p env arm.1 arm.2 value ∧
        IR.EvalBodyIR p ((name, value) :: env) steps returnValue result := by
  cases lease with
  | noLease =>
    exact IR.evalSelectIR_iff (arms := [("noLease", missing), ("held", held)])
      (arm := ("noLease", missing)) subjectValue rfl
  | held =>
    exact IR.evalSelectIR_iff (arms := [("noLease", missing), ("held", held)])
      (arm := ("held", held)) subjectValue rfl

/-- Reading the fields through the matched subject returns the ID and expiry
observed from that same held case. -/
theorem held_payload_preserved {word : Type} (decode : word → Int) {id expiresAt : word}
    {p : IR.Program} {env : List (String × Result)} {subject : IR.Expr} {idType expiryType : String}
    (subjectValue : IR.EvalIR p env subject ((LeaseChoice.held id expiresAt).observe decode)) :
    IR.EvalIR p env (.part subject "id" idType) (.number (decode id)) ∧
      IR.EvalIR p env (.part subject "expiresAt" expiryType) (.number (decode expiresAt)) :=
  ⟨.choicePart subjectValue rfl, .choicePart subjectValue rfl⟩

end Buttermilk
