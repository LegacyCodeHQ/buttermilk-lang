import Buttermilk.File

/-!
# Equal syntax

Whether two files are written alike, decided. Lean derives this for each piece of
syntax but a value, whose steps, arms and branches hold values in turn; for a
value, `Value.same` compares them part by part, and is equality.
-/

namespace Buttermilk

mutual
/-- Whether two values are written alike, part by part. -/
def Value.same : Value → Value → Bool
  | .decimal t p, .decimal t' p' => t == t' && p == p'
  | .number t p, .number t' p' => t == t' && p == p'
  | .text t p, .text t' p' => t == t' && p == p'
  | .parts ps p, .parts ps' p' => Value.sameFields ps ps' && p == p'
  | .tag n ps, .tag n' ps' => n == n' && Value.sameFields ps ps'
  | .path n ps, .path n' ps' => n == n' && ps == ps'
  | .binary o l r, .binary o' l' r' => o == o' && l.same l' && r.same r'
  | .call f as, .call f' as' => f == f' && Value.sameList as as'
  | .range s u p, .range s' u' p' => s.same s' && u.same u' && p == p'
  | .list is p, .list is' p' => Value.sameList is is' && p == p'
  | .listAppend t i m r, .listAppend t' i' m' r' => t.same t' && i.same i' && m == m' && r == r'
  | .method t f as r, .method t' f' as' r' => t.same t' && f == f' && Value.sameList as as' && r == r'
  | .forValue i c ct a ini b p, .forValue i' c' ct' a' ini' b' p' =>
    i == i' && c.same c' && ct == ct' && a == a' && ini.same ini' && Value.sameBranch b b' && p == p'
  | .matchValue s ps as p, .matchValue s' ps' as' p' => s == s' && ps == ps' && Value.sameArms as as' && p == p'
  | .matchCall f args arms p, .matchCall f' args' arms' p' =>
    f == f' && Value.sameList args args' && Value.sameArms arms arms' && p == p'
  | .ifValue o l r t y n p, .ifValue o' l' r' t' y' n' p' =>
    o == o' && l.same l' && r.same r' && t == t' && Value.sameBranch y y' && Value.sameBranch n n' && p == p'
  | .convert t v, .convert t' v' => t == t' && v.same v'
  | _, _ => false

def Value.sameList : List Value → List Value → Bool
  | [], [] => true
  | v :: vs, v' :: vs' => v.same v' && Value.sameList vs vs'
  | _, _ => false

def Value.sameFields : List (Name × Value) → List (Name × Value) → Bool
  | [], [] => true
  | (n, v) :: vs, (n', v') :: vs' => n == n' && v.same v' && Value.sameFields vs vs'
  | _, _ => false

def Value.sameStep : StepOf Value → StepOf Value → Bool
  | .bind n t v, .bind n' t' v' => n == n' && t == t' && v.same v'
  | .call c o as, .call c' o' as' => c == c' && o == o' && Value.sameList as as'
  | .ask n t c o as, .ask n' t' c' o' as' => n == n' && t == t' && c == c' && o == o' && Value.sameList as as'
  | _, _ => false

def Value.sameSteps : List (StepOf Value) → List (StepOf Value) → Bool
  | [], [] => true
  | s :: ss, s' :: ss' => Value.sameStep s s' && Value.sameSteps ss ss'
  | _, _ => false

def Value.sameStepsOf : Option (List (StepOf Value)) → Option (List (StepOf Value)) → Bool
  | none, none => true
  | some ss, some ss' => Value.sameSteps ss ss'
  | _, _ => false

def Value.sameBranch : ConditionalBranch Value → ConditionalBranch Value → Bool
  | ⟨s, r⟩, ⟨s', r'⟩ => Value.sameStepsOf s s' && r.same r'

def Value.sameArm : MatchArm Value → MatchArm Value → Bool
  | ⟨t, s, r⟩, ⟨t', s', r'⟩ => t == t' && Value.sameStepsOf s s' && r.same r'

def Value.sameArms : List (MatchArm Value) → List (MatchArm Value) → Bool
  | [], [] => true
  | a :: as, a' :: as' => Value.sameArm a a' && Value.sameArms as as'
  | _, _ => false
end

mutual
theorem Value.eq_of_same : (a b : Value) → a.same b = true → a = b
  | .decimal .., b, h | .number .., b, h | .text .., b, h | .path .., b, h => by cases b <;> simp_all [Value.same]
  | .parts ps _, b, h => by
    cases b with
    | parts ps' _ =>
      simp only [Value.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [Value.eq_of_sameFields ps ps' h.1, h.2]
    | _ => simp [Value.same] at h
  | .tag _ ps, b, h => by
    cases b with
    | tag _ ps' =>
      simp only [Value.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, Value.eq_of_sameFields ps ps' h.2]
    | _ => simp [Value.same] at h
  | .binary _ l r, b, h => by
    cases b with
    | binary _ l' r' =>
      simp only [Value.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, Value.eq_of_same l l' h.1.2, Value.eq_of_same r r' h.2]
    | _ => simp [Value.same] at h
  | .call _ as, b, h => by
    cases b with
    | call _ as' =>
      simp only [Value.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, Value.eq_of_sameList as as' h.2]
    | _ => simp [Value.same] at h
  | .range s u _, b, h => by
    cases b with
    | range s' u' _ =>
      simp only [Value.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [Value.eq_of_same s s' h.1.1, Value.eq_of_same u u' h.1.2, h.2]
    | _ => simp [Value.same] at h
  | .list is _, b, h => by
    cases b with
    | list is' _ =>
      simp only [Value.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [Value.eq_of_sameList is is' h.1, h.2]
    | _ => simp [Value.same] at h
  | .listAppend t i _ _, b, h => by
    cases b with
    | listAppend t' i' _ _ =>
      simp only [Value.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [Value.eq_of_same t t' h.1.1.1, Value.eq_of_same i i' h.1.1.2, h.1.2, h.2]
    | _ => simp [Value.same] at h
  | .method t _ as _, b, h => by
    cases b with
    | method t' _ as' _ =>
      simp only [Value.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [Value.eq_of_same t t' h.1.1.1, h.1.1.2, Value.eq_of_sameList as as' h.1.2, h.2]
    | _ => simp [Value.same] at h
  | .forValue _ c _ _ ini br _, b, h => by
    cases b with
    | forValue _ c' _ _ ini' br' _ =>
      simp only [Value.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1.1.1.1, Value.eq_of_same c c' h.1.1.1.1.1.2, h.1.1.1.1.2, h.1.1.1.2,
        Value.eq_of_same ini ini' h.1.1.2, Value.eq_of_sameBranch br br' h.1.2, h.2]
    | _ => simp [Value.same] at h
  | .matchValue _ _ as _, b, h => by
    cases b with
    | matchValue _ _ as' _ =>
      simp only [Value.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, h.1.1.2, Value.eq_of_sameArms as as' h.1.2, h.2]
    | _ => simp [Value.same] at h
  | .matchCall _ args arms _, b, h => by
    cases b with
    | matchCall _ args' arms' _ =>
      simp only [Value.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, Value.eq_of_sameList args args' h.1.1.2, Value.eq_of_sameArms arms arms' h.1.2, h.2]
    | _ => simp [Value.same] at h
  | .ifValue _ l r _ y n _, b, h => by
    cases b with
    | ifValue _ l' r' _ y' n' _ =>
      simp only [Value.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1.1.1.1, Value.eq_of_same l l' h.1.1.1.1.1.2, Value.eq_of_same r r' h.1.1.1.1.2, h.1.1.1.2,
        Value.eq_of_sameBranch y y' h.1.1.2, Value.eq_of_sameBranch n n' h.1.2, h.2]
    | _ => simp [Value.same] at h
  | .convert _ v, b, h => by
    cases b with
    | convert _ v' =>
      simp only [Value.same, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, Value.eq_of_same v v' h.2]
    | _ => simp [Value.same] at h

theorem Value.eq_of_sameList : (a b : List Value) → Value.sameList a b = true → a = b
  | [], [], _ => rfl
  | v :: vs, v' :: vs', h => by
    simp only [Value.sameList, Bool.and_eq_true] at h
    rw [Value.eq_of_same v v' h.1, Value.eq_of_sameList vs vs' h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Value.sameList] at h

theorem Value.eq_of_sameFields : (a b : List (Name × Value)) → Value.sameFields a b = true → a = b
  | [], [], _ => rfl
  | (n, v) :: vs, (n', v') :: vs', h => by
    simp only [Value.sameFields, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, Value.eq_of_same v v' h.1.2, Value.eq_of_sameFields vs vs' h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Value.sameFields] at h

theorem Value.eq_of_sameStep : (a b : StepOf Value) → Value.sameStep a b = true → a = b
  | .bind _ _ v, .bind _ _ v', h => by
    simp only [Value.sameStep, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, h.1.2, Value.eq_of_same v v' h.2]
  | .call _ _ as, .call _ _ as', h => by
    simp only [Value.sameStep, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, h.1.2, Value.eq_of_sameList as as' h.2]
  | .ask _ _ _ _ as, .ask _ _ _ _ as', h => by
    simp only [Value.sameStep, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, Value.eq_of_sameList as as' h.2]
  | .bind .., .call .., h | .bind .., .ask .., h | .call .., .bind .., h | .call .., .ask .., h
  | .ask .., .bind .., h | .ask .., .call .., h => by simp [Value.sameStep] at h

theorem Value.eq_of_sameSteps : (a b : List (StepOf Value)) → Value.sameSteps a b = true → a = b
  | [], [], _ => rfl
  | s :: ss, s' :: ss', h => by
    simp only [Value.sameSteps, Bool.and_eq_true] at h
    rw [Value.eq_of_sameStep s s' h.1, Value.eq_of_sameSteps ss ss' h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Value.sameSteps] at h

theorem Value.eq_of_sameStepsOf : (a b : Option (List (StepOf Value))) → Value.sameStepsOf a b = true → a = b
  | none, none, _ => rfl
  | some ss, some ss', h => by
    simp only [Value.sameStepsOf] at h
    rw [Value.eq_of_sameSteps ss ss' h]
  | none, some _, h | some _, none, h => by simp [Value.sameStepsOf] at h

theorem Value.eq_of_sameBranch : (a b : ConditionalBranch Value) → Value.sameBranch a b = true → a = b
  | ⟨s, r⟩, ⟨s', r'⟩, h => by
    simp only [Value.sameBranch, Bool.and_eq_true] at h
    rw [Value.eq_of_sameStepsOf s s' h.1, Value.eq_of_same r r' h.2]

theorem Value.eq_of_sameArm : (a b : MatchArm Value) → Value.sameArm a b = true → a = b
  | ⟨_, s, r⟩, ⟨_, s', r'⟩, h => by
    simp only [Value.sameArm, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1.1, Value.eq_of_sameStepsOf s s' h.1.2, Value.eq_of_same r r' h.2]

theorem Value.eq_of_sameArms : (a b : List (MatchArm Value)) → Value.sameArms a b = true → a = b
  | [], [], _ => rfl
  | x :: xs, x' :: xs', h => by
    simp only [Value.sameArms, Bool.and_eq_true] at h
    rw [Value.eq_of_sameArm x x' h.1, Value.eq_of_sameArms xs xs' h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Value.sameArms] at h
end

mutual
theorem Value.same_refl : (a : Value) → a.same a = true
  | .decimal .. | .number .. | .text .. | .path .. => by simp [Value.same]
  | .parts ps _ | .tag _ ps => by simp [Value.same, Value.sameFields_refl ps]
  | .binary _ l r => by simp [Value.same, Value.same_refl l, Value.same_refl r]
  | .call _ as => by simp [Value.same, Value.sameList_refl as]
  | .range s u _ => by simp [Value.same, Value.same_refl s, Value.same_refl u]
  | .list is _ => by simp [Value.same, Value.sameList_refl is]
  | .listAppend t i _ _ => by simp [Value.same, Value.same_refl t, Value.same_refl i]
  | .method t _ as _ => by simp [Value.same, Value.same_refl t, Value.sameList_refl as]
  | .forValue _ c _ _ ini br _ => by
    simp [Value.same, Value.same_refl c, Value.same_refl ini, Value.sameBranch_refl br]
  | .matchValue _ _ as _ => by simp [Value.same, Value.sameArms_refl as]
  | .matchCall _ args arms _ => by simp [Value.same, Value.sameList_refl args, Value.sameArms_refl arms]
  | .ifValue _ l r _ y n _ => by
    simp [Value.same, Value.same_refl l, Value.same_refl r, Value.sameBranch_refl y, Value.sameBranch_refl n]
  | .convert _ v => by simp [Value.same, Value.same_refl v]

theorem Value.sameList_refl : (a : List Value) → Value.sameList a a = true
  | [] => by simp [Value.sameList]
  | v :: vs => by simp [Value.sameList, Value.same_refl v, Value.sameList_refl vs]

theorem Value.sameFields_refl : (a : List (Name × Value)) → Value.sameFields a a = true
  | [] => by simp [Value.sameFields]
  | (_, v) :: vs => by simp [Value.sameFields, Value.same_refl v, Value.sameFields_refl vs]

theorem Value.sameStep_refl : (a : StepOf Value) → Value.sameStep a a = true
  | .bind _ _ v => by simp [Value.sameStep, Value.same_refl v]
  | .call _ _ as | .ask _ _ _ _ as => by simp [Value.sameStep, Value.sameList_refl as]

theorem Value.sameSteps_refl : (a : List (StepOf Value)) → Value.sameSteps a a = true
  | [] => by simp [Value.sameSteps]
  | s :: ss => by simp [Value.sameSteps, Value.sameStep_refl s, Value.sameSteps_refl ss]

theorem Value.sameStepsOf_refl : (a : Option (List (StepOf Value))) → Value.sameStepsOf a a = true
  | none => by simp [Value.sameStepsOf]
  | some ss => by simp [Value.sameStepsOf, Value.sameSteps_refl ss]

theorem Value.sameBranch_refl : (a : ConditionalBranch Value) → Value.sameBranch a a = true
  | ⟨s, r⟩ => by simp [Value.sameBranch, Value.sameStepsOf_refl s, Value.same_refl r]

theorem Value.sameArm_refl : (a : MatchArm Value) → Value.sameArm a a = true
  | ⟨_, s, r⟩ => by simp [Value.sameArm, Value.sameStepsOf_refl s, Value.same_refl r]

theorem Value.sameArms_refl : (a : List (MatchArm Value)) → Value.sameArms a a = true
  | [] => by simp [Value.sameArms]
  | x :: xs => by simp [Value.sameArms, Value.sameArm_refl x, Value.sameArms_refl xs]
end

instance : DecidableEq Value := fun a b =>
  if h : a.same b then isTrue (Value.eq_of_same a b h)
  else isFalse fun e => h (e ▸ Value.same_refl a)

deriving instance DecidableEq for StepOf, MatchArm, ConditionalBranch, Condition, OpForm, ValueDecl, OpDecl,
  ParamDecl, Promise, Assumption, ContractOpDecl, ClauseOffset, FieldAddend, Predicate, ClaimEach, Claim, FnDecl,
  TestLine, TestDecl, PlatformItem, PlatformDecl, Decl, Import, File

end Buttermilk
