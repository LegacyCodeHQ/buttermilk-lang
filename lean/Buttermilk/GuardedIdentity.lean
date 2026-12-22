import Buttermilk.OrderingClaim

/-!
# An unrelated identity preserves an input

When the compared text identities differ, a pure function can guarantee
that it returns its input record unchanged. The check follows the branch
selected by that same comparison.
-/

namespace Buttermilk.Verification.GuardedIdentity

open OrderingClaim (inputType)
open RelationalGuards (Path read_evaluated_path)

structure Rule where
  subject : Name
  input : Name
  left : Name
  leftParts : List Name
  right : Name
  rightParts : List Name

def Rule.given (q : Rule) : Condition :=
  .compare (.path q.left q.leftParts) .ne (.path q.right q.rightParts)

def Rule.holds (q : Rule) : Condition :=
  .compare (.path q.subject []) .eq (.path q.input [])

def rule? (c : Claim) : Option Rule :=
  match c.given, c.holds with
  | some (.compare (.path left lp) .ne (.path right rp)), .compare (.path result []) .eq (.path input []) =>
    some ⟨result, input, left, lp, right, rp⟩
  | _, _ => none

theorem rule_details {c : Claim} {q : Rule} (rule : rule? c = some q) :
    c.given = some q.given ∧ c.holds = q.holds := by
  unfold rule? at rule
  split at rule <;> try contradiction
  cases rule
  simp_all [Rule.given, Rule.holds]

def textBacked (file : File) (ty : String) : Bool :=
  match file.typeNamed? ty with
  | some { body := .stored r, .. } => r.text == "string"
  | _ => false

def recordType (file : File) (ty : String) : Bool :=
  match file.typeNamed? ty with
  | some { body := .parts _, .. } => true
  | _ => false

private theorem textShape {file : File} {ty : String} {r : Result}
    (checked : textBacked file ty = true) (shape : HasShape file r ty) : ∃ t, r = .text t := by
  unfold textBacked at checked
  split at checked <;> try contradiction
  rename_i d repr found
  cases shape <;> simp_all [storedNumberAdmitted, File.rangeItem?]

theorem recordShape {file : File} {ty : String} {r : Result}
    (checked : recordType file ty = true) (shape : HasShape file r ty) : ∃ fs, r = .parts fs := by
  unfold recordType at checked
  split at checked <;> try contradiction
  rename_i d ps found
  cases shape <;> simp_all [File.rangeItem?]

theorem inputText {file : File} {f : FnDecl} {head : Name} {parts : List Name} {args : List Result}
    (listOK : ListOK file) (shape : ShapeArgs file args f.params)
    (checked : (inputType file f.params head parts).any (textBacked file) = true) :
    ∃ root s, (bindParams f.params args).lookup head.text = some root ∧ root.project parts = some (.text s) := by
  unfold inputType at checked
  cases found : f.params.find? (·.name.text == head.text) <;> simp [found] at checked
  rename_i param
  obtain ⟨r, seen, shaped⟩ := shapedParameter shape found
  cases follow : followParts file param.type.text parts <;> simp [follow] at checked
  obtain ⟨value, projected, typed⟩ := project_shape file listOK parts r _ _ shaped follow
  obtain ⟨s, rfl⟩ := textShape checked typed
  exact ⟨r, s, seen, projected⟩

def Rule.valid (q : Rule) (file : File) (f : FnDecl) : Bool :=
  q.subject.text == "result" && q.input.text != "result" && q.left.text != "result" && q.right.text != "result" &&
  (inputType file f.params q.input []).any (· == f.result.text) && recordType file f.result.text &&
  (inputType file f.params q.left q.leftParts).any (textBacked file) &&
  (inputType file f.params q.right q.rightParts).any (textBacked file)

private def reads (head : Name) (parts : List Name) (other : Name) (tail : List Name) : Bool :=
  head.text == other.text && parts.map Name.text == tail.map Name.text

private def whenDifferent (op : Op) (yes no : ConditionalBranch Value) : Option (ConditionalBranch Value) :=
  match op with
  | .equal => some no
  | .notEqual => some yes
  | _ => none

private def returnsInput (file : File) (ty : String) (q : Rule) (branch : ConditionalBranch Value) : Bool :=
  (branch.steps.getD []).isEmpty &&
    (match branch.result with
     | .path head [] => head.text == q.input.text && (choiceOf? file ty head.text).isNone
     | _ => false)

def Rule.proves (q : Rule) (file : File) (f : FnDecl) : Bool :=
  match f.steps, f.returnValue with
  | [], .ifValue op (.path l ls) (.path r rs) ty yes no _ =>
    reads l ls q.left q.leftParts && reads r rs q.right q.rightParts &&
      (choiceOf? file ty l.text).isNone && (choiceOf? file ty r.text).isNone &&
      (whenDifferent op.op yes no).any (returnsInput file f.result.text q)
  | _, _ => false

private theorem return_sound {q : Rule} {file : File} {ty : String} {branch : ConditionalBranch Value}
    {env : Env} {original r : Result}
    (checked : returnsInput file ty q branch = true)
    (bound : env.lookup q.input.text = some original)
    (run : SourceEvaluatesBody file true env (branch.steps.getD []) branch.result ty r) : r = original := by
  unfold returnsInput at checked
  simp only [Bool.and_eq_true, List.isEmpty_iff] at checked
  obtain ⟨empty, tag⟩ := checked
  rw [empty] at run
  split at tag <;> try contradiction
  rename_i head path
  rw [path] at run
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at tag
  cases run with
  | ret result =>
    rw [← tag.1] at bound
    cases result with
    | tagAlone found => rw [found] at tag; simp at tag
    | param _ seen read _ => simp_all [Result.project]
    | value _ missing _ _ _ _ => rw [missing] at bound; contradiction

private theorem readText {head : Name} {parts : List Name} {other : Name} {tail : List Name}
    {file : File} {env : Env} {ty a : String} {r : Result}
    (names : reads head parts other tail = true)
    (noTag : (choiceOf? file ty head.text).isNone = true)
    (found : (OrderingClaim.path other tail).read env = some (.text a))
    (run : SourceEvaluates file true env (.path head parts) ty r) : r = .text a := by
  simp only [reads, Bool.and_eq_true, beq_iff_eq] at names
  have source : (OrderingClaim.path head parts).read env = some (.text a) := by
    simpa [OrderingClaim.path, names.1, names.2] using found
  simpa [Result.project] using read_evaluated_path (suffix := []) (Option.isNone_iff_eq_none.mp noTag) (by simpa [OrderingClaim.path] using source) run

theorem Rule.proves_sound {q : Rule} {file : File} {f : FnDecl} {env : Env} {r original : Result} {a b : String}
    (checked : q.proves file f = true)
    (input : env.lookup q.input.text = some original)
    (first : (OrderingClaim.path q.left q.leftParts).read env = some (.text a))
    (second : (OrderingClaim.path q.right q.rightParts).read env = some (.text b))
    (different : a ≠ b)
    (run : SourceEvaluatesBody file true env f.steps f.returnValue f.result.text r) : r = original := by
  unfold Rule.proves at checked
  split at checked <;> try contradiction
  rename_i op l ls rr rs ty yes no _ empty expression
  rw [empty, expression] at run
  simp only [Bool.and_eq_true] at checked
  obtain ⟨⟨⟨⟨left, right⟩, lTag⟩, rTag⟩, known⟩ := checked
  cases run with
  | ret result =>
    cases result with
    | ifValue _ aEval bEval branch =>
      have ha := readText left lTag first aEval
      have hb := readText right rTag second bEval
      rw [ha, hb] at branch
      cases choice : op.op <;> simp [whenDifferent, choice] at known
      case equal =>
        simp [choice, Op.test, different] at branch
        exact return_sound known input branch
      case notEqual =>
        simp [choice, Op.test, different] at branch
        exact return_sound known input branch

end Buttermilk.Verification.GuardedIdentity
