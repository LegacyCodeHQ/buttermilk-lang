import Buttermilk.Bounds

/-! Check each call in its own lexical scope. A function's own requirement bounds its parameter. Other parameters and platform
answers still hide globals of the same name. -/

namespace Buttermilk.Verification

structure Obligation where
  fn : String
  pre : Predicate
  scope : Scope
  arg : Value
  type : String

/-- A literal can be named repeatedly, including by a forward global reference. -/
def bindLocal (file : File) (s : Scope) (n t : Name) (v : Value) : Scope :=
  (n.text, atom file s file.values.length v t.text) :: s

/-- Evaluation of a binding preserves the correspondence of the two scopes. -/
theorem bindLocal_sound {file : File} {s : Scope} {env : Env} {n t : Name}
    {v : Value} {r : Result} (hs : Models s env) (he : Evaluates file env v t.text r) :
    Models (bindLocal file s n t v) ((n.text, r) :: env) :=
  hs.bind n.text fun _ ha => atom_sound hs _ ha he

/-- The type checker has already checked the arity and the clause subject. -/
def obligation (file : File) (s : Scope) (key : String) (args : List Value) : List Obligation :=
  match file.fnNamed? key, args with
  | some { pre := some c, params := [p], .. }, [v] => [⟨key, c, s, v, p.type.text⟩]
  | _, _ => []

mutual
/-- Nested calls have obligations even when their enclosing call has none. -/
def calls (file : File) (s : Scope) : Value → List Obligation
  | .call fn args => obligation file s fn.text args ++ argCalls file s args
  | .method v fn args receiver =>
    obligation file s (methodKey receiver fn.text) (v :: args) ++ calls file s v ++ argCalls file s args
  | .binary _ a b => calls file s a ++ calls file s b
  | .tag _ fields | .parts fields _ => fieldCalls file s fields
  | .list vs _ => argCalls file s vs
  | _ => []

def argCalls (file : File) (s : Scope) : List Value → List Obligation
  | [] => []
  | v :: vs => calls file s v ++ argCalls file s vs

def fieldCalls (file : File) (s : Scope) : List (Name × Value) → List Obligation
  | [] => []
  | (_, v) :: vs => calls file s v ++ fieldCalls file s vs
end

def bodyCalls (file : File) (ret : Value) : Scope → List Step → List Obligation
  | s, [] => calls file s ret
  | s, .bind n t v :: rest =>
    calls file s v ++ bodyCalls file ret (bindLocal file s n t v) rest
  | s, .call _ _ args :: rest => argCalls file s args ++ bodyCalls file ret s rest
  | s, .ask n _ _ _ args :: rest =>
    argCalls file s args ++ bodyCalls file ret ((n.text, none) :: s) rest

def testCalls (file : File) : Scope → List TestLine → List Obligation
  | _, [] => []
  | s, .bind n t v :: rest =>
    calls file s v ++ testCalls file (bindLocal file s n t v) rest
  | s, .run _ args :: rest => argCalls file s args ++ testCalls file s rest
  | s, .answer _ _ args v :: rest =>
    argCalls file s args ++ calls file s v ++ testCalls file s rest

/-- Only a declared requirement supplies bounds for a parameter. -/
def callerScope (f : FnDecl) : Scope :=
  match f.pre, f.params with
  | some c, [p] => [(p.name.text, some (input (some c)))]
  | _, _ => f.params.map fun p => (p.name.text, none)

/-- Every admitted argument represents the bounds assumed inside its caller. -/
theorem callerScope_sound {f : FnDecl} {p : ParamDecl} {c : Predicate}
    (hp : f.params = [p]) (hc : f.pre = some c) {x : Int} (hx : Admitted f.pre x) :
    Models (callerScope f) (bindParams f.params [.number x]) := by
  rw [hc] at hx
  simp only [callerScope, hp, hc, bindParams]
  exact empty_models.bind _ (by intro i hi; cases hi; exact input_contains hx)

/-- Visit every syntactic context in which a pure function can be called. -/
def obligations (file : File) : List Obligation :=
  file.decls.flatMap fun
    | .value v => calls file [] v.value
    | .fn f => bodyCalls file f.returnValue (callerScope f) f.steps
    | .op { form := .defined _ a b body, .. } => calls file [(a.text, none), (b.text, none)] body
    | .test t => testCalls file [] t.lines
    | _ => []

/-- Mark the first token of the argument, including when a name resolves to
a different literal or an expression is outside this slice. -/
def firstToken : Value → String
  | .path n _ | .call n _ | .tag n _ => n.text
  | .number text _ => text
  | .binary _ left _ | .method left .. => firstToken left
  | .list .. => "["
  | .parts .. => "("
  | .text .. => "\""

/-- No proof is a compile-time failure, distinct from a known false comparison. -/
def argumentErrors (file : File) (o : Obligation) : List Error :=
  let bad := fun (why : String) => [{
    id := ErrorId.K4, position := o.arg.position, found := Found.text (firstToken o.arg)
    message := s!"cannot establish `{describe o.pre}` for `{o.fn}`: {why}"
    fix := "pass a value known to meet the requirement or strengthen the caller’s requirement" : Error }]
  match atom file o.scope file.values.length o.arg o.type with
  | none => bad "the argument has no known lower bound"
  | some b => if lower o.pre ≤ b.lo then [] else bad s!"the known lower bound is {b.lo}, need at least {lower o.pre}"

def preErrors (file : File) : List Error :=
  (obligations file).flatMap (argumentErrors file)

/-- Every collected call that passes meets its requirement for every evaluation
of its argument in an environment represented by its lexical scope. -/
theorem preconditions_sound (file : File) (ok : preErrors file = [])
    (o : Obligation) (mem : o ∈ obligations file) {env : Env} {r : Result}
    (hs : Models o.scope env) (he : Evaluates file env o.arg o.type r) :
    ∃ x, r = .number x ∧ Holds o.pre x := by
  have h := List.flatMap_eq_nil_iff.mp ok o mem
  unfold argumentErrors at h
  dsimp only at h
  split at h
  · contradiction
  · rename_i b ha
    split at h
    · rename_i hlo
      obtain ⟨x, hr, hx, _⟩ := atom_sound hs _ ha he
      exact ⟨x, hr, (holds_iff _ _).mpr (Int.le_trans hlo hx)⟩
    · contradiction

end Buttermilk.Verification
