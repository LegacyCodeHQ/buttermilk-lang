import Buttermilk.Relations

/-! A pure conditional return can exclude a choice under an order on input paths.
The checker uses the order to discard unreachable arms and checks every arm it
cannot discard. -/

namespace Buttermilk.Verification.OrderingClaim

open RelationalGuards

structure Rule where
  left : Name
  leftParts : List Name
  order : Comparison
  right : Name
  rightParts : List Name
  excluded : Name

def rule? (c : Claim) : Option Rule :=
  match c.given, c.holds with
  | some (.compare (.path left ls) order (.path right rs)),
      .compare (.path result []) .ne (.path excluded []) =>
    if result.text == "result" && left.text != "result" && right.text != "result" && excluded.text != "result" then
      match order with
      | .lt | .le | .gt | .ge => some ⟨left, ls, order, right, rs, excluded⟩
      | _ => none
    else none
  | _, _ => none

theorem rule?_details {c : Claim} {q : Rule} (known : rule? c = some q) :
    c.given = some (.compare (.path q.left q.leftParts) q.order (.path q.right q.rightParts)) ∧
    (∃ result, c.holds = .compare (.path result []) .ne (.path q.excluded []) ∧ result.text = "result") ∧
    q.left.text ≠ "result" ∧ q.right.text ≠ "result" ∧ q.excluded.text ≠ "result" := by
  unfold rule? at known
  split at known <;> try contradiction
  rename_i left ls order right rs result excluded g h
  split at known <;> try contradiction
  rename_i names
  cases order <;> simp at known <;> subst q <;>
    simp_all [Bool.and_eq_true, beq_iff_eq]

def inputType (file : File) (params : List ParamDecl) (n : Name) (parts : List Name) : Option String := do
  let param ← params.find? (·.name.text == n.text)
  followParts file param.type.text parts

def Rule.valid (q : Rule) (file : File) (f : FnDecl) : Bool :=
  (inputType file f.params q.left q.leftParts).any (intBacked file) &&
    (inputType file f.params q.right q.rightParts).any (intBacked file) &&
    !f.params.any (·.name.text == q.excluded.text) &&
    (choiceOf? file f.result.text q.excluded.text).any (·.parts.isEmpty)

def path (head : Name) (parts : List Name) : Path := ⟨head.text, parts.map Name.text⟩

private def initial (q : Rule) : State :=
  let a := path q.left q.leftParts
  let b := path q.right q.rightParts
  match q.order with
  | .lt => { edges := [⟨a, b, true⟩] }
  | .le => { edges := [⟨a, b, false⟩] }
  | .gt => { edges := [⟨b, a, true⟩] }
  | .ge => { edges := [⟨b, a, false⟩] }
  | _ => {}

private theorem initial_sound {q : Rule} {env : Env} {a b : Int}
    (left : (path q.left q.leftParts).read env = some (.number a))
    (right : (path q.right q.rightParts).read env = some (.number b))
    (ordered : compare q.order a b = true) : RelationalGuards.Models (initial q) env := by
  constructor
  · intro edge member
    cases h : q.order <;> simp [initial, h] at member <;> subst edge <;>
      simp [Edge.holds, RelationalGuards.ordered, left, right, RelationalGuards.compare, h] at * <;> assumption
  · intro _ _ member
    cases h : q.order <;> simp [initial, h] at member

private def branchOrder (op : Op) (taken : Bool) : Option Comparison :=
  match op, taken with
  | .less, true | .greaterEqual, false => some .lt
  | .lessEqual, true | .greater, false => some .le
  | .greater, true | .lessEqual, false => some .gt
  | .greaterEqual, true | .less, false => some .ge
  | _, _ => none

private def selects (file : File) (ty : String) (state : State) (op : Op) (taken : Bool)
    (left right : Value) : Bool :=
  match left, right, branchOrder op taken with
  | .path a ls, .path b rs, some relation =>
    (choiceOf? file ty a.text).isNone && (choiceOf? file ty b.text).isNone &&
      RelationalGuards.proves state (path a ls) (path b rs) relation
  | _, _, _ => false

private theorem branchOrder_sound {op : Op} {taken : Bool} {relation : Comparison} {a b : Int}
    (found : branchOrder op taken = some relation) (holds : compare relation a b = true) :
    op.test (.number a) (.number b) = taken := by
  cases op <;> cases taken <;> simp [branchOrder] at found <;>
    subst relation <;> simp [RelationalGuards.compare, Op.test] at * <;> omega

private theorem selects_sound {file : File} {ty : String} {state : State} {op : Op} {taken : Bool}
    {left right : Value} {env : Env} {a b : Result}
    (checked : selects file ty state op taken left right = true) (models : RelationalGuards.Models state env)
    (first : SourceEvaluates file true env left ty a) (second : SourceEvaluates file true env right ty b) :
    op.test a b = taken := by
  cases left <;> cases right <;> try simp [selects] at checked
  case path.path l ls r rs =>
    cases found : branchOrder op taken <;> simp [found] at checked
    obtain ⟨⟨leftChoice, rightChoice⟩, evidence⟩ := checked
    obtain ⟨x, y, seenLeft, seenRight, order⟩ := RelationalGuards.proves_sound models evidence
    have aEq := read_evaluated_path (suffix := []) leftChoice (by simpa [path] using seenLeft) first
    have bEq := read_evaluated_path (suffix := []) rightChoice (by simpa [path] using seenRight) second
    simp only [Result.project, Option.some.injEq] at aEq bEq
    subst a b
    exact branchOrder_sound found order

private def check (q : Rule) (file : File) (resultType : String) (state : State) :
    Nat → List Step → Value → Bool
  | fuel + 1, [], .ifValue op left right ty yes no _ =>
    (selects file ty state op.op false left right ||
      check q file resultType state fuel (yes.steps.getD []) yes.result) &&
    (selects file ty state op.op true left right ||
      check q file resultType state fuel (no.steps.getD []) no.result)
  | _ + 1, [], .path tag [] =>
    tag.text != q.excluded.text && (choiceOf? file resultType tag.text).isSome
  | _, _, _ => false

private theorem check_sound (q : Rule) (file : File) (resultType : String) (state : State) :
    ∀ fuel {steps : List Step} {value : Value} {env : Env} {result : Result},
      RelationalGuards.Models state env → check q file resultType state fuel steps value = true →
      SourceEvaluatesBody file true env steps value resultType result → result ≠ .tag q.excluded.text []
  | 0, _, _, _, _, _, ok, _ => by simp [check] at ok
  | fuel + 1, steps, value, env, result, modeled, ok, run => by
    cases steps with
    | cons => simp [check] at ok
    | nil =>
      cases run with
      | ret evaluated =>
        cases value <;> try simp [check] at ok
        case path tag parts =>
          cases parts <;> simp [check] at ok
          obtain ⟨different, choice⟩ := ok
          obtain ⟨decl, declared⟩ := Option.isSome_iff_exists.mp choice
          cases evaluated with
          | tagAlone _ => simp [different]
          | param notTag _ _ _ => rw [notTag rfl] at declared; contradiction
          | value notTag _ _ _ _ _ => rw [notTag rfl] at declared; contradiction
        case ifValue op left right ty yes no pos =>
          try simp only [check, Bool.and_eq_true, Bool.or_eq_true] at ok
          cases evaluated with
          | ifValue _ first second branch =>
            split at branch
            · rcases ok.1 with impossible | safe
              · simp_all [selects_sound impossible modeled first second]
              · exact check_sound q file resultType state fuel modeled safe branch
            · rcases ok.2 with impossible | safe
              · simp_all [selects_sound impossible modeled first second]
              · exact check_sound q file resultType state fuel modeled safe branch

def Rule.proves (q : Rule) (file : File) (f : FnDecl) : Bool :=
  check q file f.result.text (initial q) 256 f.steps f.returnValue

theorem Rule.proves_sound {q : Rule} {file : File} {f : FnDecl} {env : Env} {result : Result} {a b : Int}
    (proof : q.proves file f = true)
    (left : (path q.left q.leftParts).read env = some (.number a))
    (right : (path q.right q.rightParts).read env = some (.number b))
    (ordered : compare q.order a b = true)
    (run : SourceEvaluatesBody file true env f.steps f.returnValue f.result.text result) :
    result ≠ .tag q.excluded.text [] :=
  check_sound q file f.result.text (initial q) 256 (initial_sound left right ordered) proof run

theorem inputNumber {file : File} {f : FnDecl} {head : Name} {parts : List Name} {args : List Result}
    (listOK : ListOK file) (shape : ShapeArgs file args f.params)
    (checked : (inputType file f.params head parts).any (intBacked file) = true) :
    ∃ root n, (bindParams f.params args).lookup head.text = some root ∧ root.project parts = some (.number n) := by
  unfold inputType at checked
  cases found : f.params.find? (·.name.text == head.text) <;> simp [found] at checked
  rename_i param
  obtain ⟨r, seen, shaped⟩ := shapedParameter shape found
  cases follow : followParts file param.type.text parts <;> simp [follow] at checked
  obtain ⟨value, projected, typed⟩ := project_shape file listOK parts r _ _ shaped follow
  obtain ⟨n, rfl⟩ := integerShape checked typed
  exact ⟨r, n, seen, projected⟩

end Buttermilk.Verification.OrderingClaim
