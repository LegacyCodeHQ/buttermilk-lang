import Buttermilk.GuardedIdentity
import Buttermilk.MatchRun

/-!
# Text comparisons after a choice guard

A preceding tag check exposes that choice's fields to a text comparison.
The comparison can determine which branch of an entry point runs.
-/

namespace Buttermilk.Verification.EntryTextGuards

open RelationalGuards (Path)
open Source

abbrev Tags := String → List String → Option String

private def follow (file : File) (tags : Tags) (root : String) :
    String → List String → List Name → Option String
  | ty, _, [] => some ty
  | ty, fields, part :: rest => do
    let fieldType ← match tags root fields with
      | none => followParts file ty [part]
      | some tag => do
        let choice ← choiceOf? file ty tag
        let field ← choice.parts.find? (·.name.text == part.text)
        pure field.type.text
    follow file tags root fieldType (fields ++ [part.text]) rest

private def inputType (file : File) (f : FnDecl) (tags : Tags)
    (name : Name) (parts : List Name) : Option String := do
  let param ← f.params.find? (·.name.text == name.text)
  follow file tags name.text param.type.text [] parts

structure Fact where
  left : Path
  right : Path
  equal : Bool

def factFor (file : File) (f : FnDecl) (tags : Tags) : Condition → Option Fact
  | .compare (.path left lp) cmp (.path right rp) => do
    let equal ← match cmp with
      | .eq => some true
      | .ne => some false
      | _ => none
    let ty ← inputType file f tags left lp
    let other ← inputType file f tags right rp
    guard (ty == other && GuardedIdentity.textBacked file ty)
    return ⟨⟨left.text, lp.map Name.text⟩, ⟨right.text, rp.map Name.text⟩, equal⟩
  | _ => none

def Fact.holds (fact : Fact) (env : Env) : Prop :=
  ∃ a b, fact.left.read env = some (.text a) ∧ fact.right.read env = some (.text b) ∧
    (a == b) = fact.equal

def Models (facts : List Fact) (env : Env) : Prop :=
  ∀ fact ∈ facts, fact.holds env

def forget (facts : List Fact) (name : String) : List Fact :=
  facts.filter fun fact => fact.left.root != name && fact.right.root != name

theorem forget_sound {facts : List Fact} {env : Env} (models : Models facts env)
    (name : String) (value : Result) : Models (forget facts name) ((name, value) :: env) := by
  intro fact member
  simp only [forget, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at member
  obtain ⟨a, b, left, right, equal⟩ := models fact member.1
  exact ⟨a, b, by simpa [Path.read, List.lookup_cons, beq_eq_false_iff_ne.mpr member.2.1] using left,
    by simpa [Path.read, List.lookup_cons, beq_eq_false_iff_ne.mpr member.2.2] using right, equal⟩

private def equalityTest (op : Op) : Option Bool :=
  match op with
  | .equal => some true
  | .notEqual => some false
  | _ => none

def decideBranch (file : File) (facts : List Fact) (ty : String) (op : Op) :
    Value → Value → Option Bool
  | .path l ls, .path r rs =>
    if (choiceOf? file ty l.text).isNone && (choiceOf? file ty r.text).isNone then do
      let equality ← equalityTest op
      let fact ← facts.find? fun fact =>
        decide (fact.left = ⟨l.text, ls.map Name.text⟩ ∧ fact.right = ⟨r.text, rs.map Name.text⟩)
      return fact.equal == equality
    else none
  | _, _ => none

private theorem path_value {file answers depth env ty calls result} {head : Name} {parts : List Name}
    {expected : Result}
    (noTag : choiceOf? file ty head.text = none)
    (found : (Path.mk head.text (parts.map Name.text)).read env = some expected)
    (run : RunValue file answers depth env (.path head parts) ty calls result) : result = expected := by
  cases run with
  | tagAlone known => rw [noTag] at known; contradiction
  | path _ read projected =>
    cases read with
    | «local» seen =>
      simp only [Path.read, seen, Option.bind_some] at found
      rw [projectNames (b := parts) (by simp [Path.names, Function.comp_def]), projected] at found
      exact Option.some.inj found
    | «global» missing _ _ => simp [Path.read, missing] at found

theorem decideBranch_sound {file facts ty op left right answers depth env lc rc a b taken}
    (models : Models facts env)
    (checked : decideBranch file facts ty op left right = some taken)
    (first : RunValue file answers depth env left ty lc a)
    (second : RunValue file answers depth env right ty rc b) :
    op.test a b = taken := by
  unfold decideBranch at checked
  split at checked <;> try contradiction
  split at checked <;> try contradiction
  · rename_i noTags
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at noTags
    obtain ⟨equality, test, rest⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨fact, found, answer⟩ := Option.bind_eq_some_iff.mp rest
    have paths := List.find?_some found
    simp only [decide_eq_true_eq] at paths
    obtain ⟨x, y, leftRead, rightRead, eq⟩ := models fact (List.mem_of_find?_eq_some found)
    rw [paths.1] at leftRead
    rw [paths.2] at rightRead
    have answer := Option.some.inj answer
    rw [path_value noTags.1 leftRead first, path_value noTags.2 rightRead second, ← answer]
    cases op <;> simp [equalityTest] at test <;> subst equality <;> simp [Op.test, bne, eq]

end Buttermilk.Verification.EntryTextGuards
