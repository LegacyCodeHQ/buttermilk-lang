import Buttermilk.ClaimValue
import Buttermilk.GuardedIdentity
import Buttermilk.Determinism

/-!
# Which items a guarantee is about

`for row in rows when row.status == open and row.launch == launch.id` (notebook:
reference/verification, A guarantee for some items). A turn of a fold may skip an
item only when what its branches say rules the condition out. This module turns the
condition into comparisons of parts of the item and of the inputs, and proves when
known comparisons refute it. A side can be a call, which stands for what it evaluates to.
-/

namespace Buttermilk.Verification.EachCondition

/-- What a comparison sees of a value. A choice is compared by its tag. -/
inductive Key where
  | int (n : Int)
  | text (s : String)
  | tag (name : String)
  | emptyList
  deriving DecidableEq

def keyOf : Result → Option Key
  | .number n => some (.int n)
  | .text s => some (.text s)
  | .tag name _ => some (.tag name)
  | .list items => if items.isEmpty then some .emptyList else none
  | _ => none

/-- What a call is given: a part of the item, a part of an input, or a number. -/
inductive Arg where
  | item (parts : List String)
  | input (name : String) (parts : List String)
  | number (n : Int)
  deriving DecidableEq

/-- A side of a comparison: a part of the item, a part of an input, a fixed value, or a part
of what a call gives. -/
inductive Operand where
  | item (parts : List String)
  | input (name : String) (parts : List String)
  | is (key : Key)
  | call (fn : String) (args : List Arg) (parts : List String)
  deriving DecidableEq

def named (parts : List String) : List Name := parts.map fun s => ⟨s, ⟨0, 0⟩⟩

def Arg.result (inputs : Env) (item : Result) : Arg → Option Result
  | .item parts => item.project (named parts)
  | .input name parts => (inputs.lookup name).bind (·.project (named parts))
  | .number n => some (.number n)

def Arg.results (inputs : Env) (item : Result) : List Arg → Option (List Result)
  | [] => some []
  | a :: as =>
    match a.result inputs item, Arg.results inputs item as with
    | some q, some qs => some (q :: qs)
    | _, _ => none

/-- What a call of `fn` evaluates to, if it does. -/
def Answer (file : File) (fn : String) (rs : List Result) (q : Result) : Prop :=
  ∃ g, file.fnNamed? fn = some g ∧
    SourceEvaluatesBody file true (bindParams g.params rs) g.steps g.returnValue g.result.text q

open Classical in
/-- A call's value. The checker never runs this: it is what a condition means. -/
noncomputable def answer (file : File) (fn : String) (rs : List Result) : Option Result :=
  if known : ∃ q, Answer file fn rs q then some known.choose else none

/-- Evaluation is deterministic, so a call has one value. -/
theorem answer_eq {file : File} (nsd : NoStoredDefinedOps file) {fn : String} {g : FnDecl} {rs : List Result} {q : Result}
    (named : file.fnNamed? fn = some g)
    (run : SourceEvaluatesBody file true (bindParams g.params rs) g.steps g.returnValue g.result.text q) :
    answer file fn rs = some q := by
  have known : ∃ q, Answer file fn rs q := ⟨q, g, named, run⟩
  unfold answer
  rw [dif_pos known]
  obtain ⟨g', named', run'⟩ := known.choose_spec
  rw [named] at named'
  cases named'
  exact congrArg some (body_deterministic nsd run' run)

/-- What an operand's path leads to, for an item and the function's inputs. -/
noncomputable def Operand.result (file : File) (inputs : Env) (item : Result) : Operand → Option Result
  | .item parts => item.project (named parts)
  | .input name parts => (inputs.lookup name).bind (·.project (named parts))
  | .is _ => none
  | .call fn args parts => ((Arg.results inputs item args).bind (answer file fn)).bind (·.project (named parts))

noncomputable def Operand.key (file : File) (inputs : Env) (item : Result) : Operand → Option Key
  | .is key => some key
  | operand => (operand.result file inputs item).bind keyOf

theorem Operand.key_is {file : File} {inputs : Env} {item : Result} (key : Key) : (Operand.is key).key file inputs item = some key := rfl

/-- The orders of two values that a comparison accepts. -/
structure Signs where
  lt : Bool
  eq : Bool
  gt : Bool
  deriving DecidableEq

def Signs.swap (s : Signs) : Signs := ⟨s.gt, s.eq, s.lt⟩

/-- Numbers compare in any order. Other values are only equal or not. -/
def Signs.test (s : Signs) : Key → Key → Bool
  | .int a, .int b => if a < b then s.lt else if a = b then s.eq else s.gt
  | .text a, .text b => s.lt == s.gt && if a = b then s.eq else s.lt
  | .tag a, .tag b => s.lt == s.gt && if a = b then s.eq else s.lt
  | .emptyList, .emptyList => s.lt == s.gt && s.eq
  | _, _ => false

theorem Signs.test_swap (s : Signs) (a b : Key) : s.swap.test b a = s.test a b := by
  obtain ⟨lt, eq, gt⟩ := s
  cases a <;> cases b <;> simp only [Signs.test, Signs.swap]
  case emptyList.emptyList => cases lt <;> cases eq <;> cases gt <;> rfl
  case int.int a b =>
    by_cases h : a < b
    · simp [h, show ¬b < a by omega, show ¬b = a by omega]
    · by_cases e : a = b
      · simp [e]
      · simp [h, e, show b < a by omega]
  all_goals
    rename_i a b
    by_cases e : a = b
    · subst e; cases lt <;> cases gt <;> simp
    · have e' : ¬b = a := fun h => e h.symm
      cases lt <;> cases gt <;> simp [e, e']

def signsOf : Comparison → Signs
  | .lt => ⟨true, false, false⟩
  | .le => ⟨true, true, false⟩
  | .eq => ⟨false, true, false⟩
  | .ne => ⟨true, false, true⟩
  | .ge => ⟨false, true, true⟩
  | .gt => ⟨false, false, true⟩

/-- The comparison an `if` makes. -/
def signsOfOp : Op → Option Signs
  | .less => some (signsOf .lt)
  | .lessEqual => some (signsOf .le)
  | .equal => some (signsOf .eq)
  | .notEqual => some (signsOf .ne)
  | .greaterEqual => some (signsOf .ge)
  | .greater => some (signsOf .gt)
  | _ => none

/-- What an operand is, whole. A fixed value is a number here. -/
def Operand.Gives (file : File) (inputs : Env) (item : Result) : Operand → Result → Prop
  | .is (.int n), q => q = .number n
  | .is _, _ => False
  | o, q => o.result file inputs item = some q

def AllGive (file : File) (inputs : Env) (item : Result) : List Operand → List Result → Prop
  | [], [] => True
  | o :: os, q :: qs => o.Gives file inputs item q ∧ AllGive file inputs item os qs
  | _, _ => False

theorem Operand.Gives.same {o : Operand} {a b : Result} (first : o.Gives file inputs v a) (second : o.Gives file inputs v b) : a = b := by
  cases o with
  | is key => cases key <;> simp_all [Operand.Gives]
  | item | input | call => simp only [Operand.Gives] at first second; rw [first] at second; exact Option.some.inj second

theorem AllGive.same : ∀ {os : List Operand} {a b : List Result}, AllGive file inputs v os a → AllGive file inputs v os b → a = b
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, first, _ | [], _, _ :: _, _, first => by simp [AllGive] at first
  | _ :: _, [], _, first, _ => by simp [AllGive] at first
  | _ :: _, _ :: _, [], _, second => by simp [AllGive] at second
  | _ :: _, _ :: _, _ :: _, first, second => by rw [first.1.same second.1, AllGive.same first.2 second.2]

/-- Two operands and the orders asked of them. -/
structure Atom where
  left : Operand
  signs : Signs
  right : Operand
  deriving DecidableEq

def Atom.swap (a : Atom) : Atom := ⟨a.right, a.signs.swap, a.left⟩

noncomputable def Atom.value (file : File) (inputs : Env) (item : Result) (a : Atom) : Bool :=
  match a.left.key file inputs item, a.right.key file inputs item with
  | some l, some r => a.signs.test l r
  | _, _ => false

theorem Atom.value_swap (file : File) (inputs : Env) (item : Result) (a : Atom) : a.swap.value file inputs item = a.value file inputs item := by
  simp only [Atom.value, Atom.swap]
  cases a.left.key file inputs item <;> cases a.right.key file inputs item <;> simp [Signs.test_swap]

/-- A comparison a branch was taken on, and how it came out. -/
structure Fact where
  atom : Atom
  truth : Bool

def Fact.Holds (file : File) (inputs : Env) (item : Result) (fact : Fact) : Prop := fact.atom.value file inputs item = fact.truth

private def onlyEqual (s : Signs) : Bool := !s.lt && s.eq && !s.gt

/-- Whether no pair of values meets both comparisons. -/
private def disjoint (a b : Signs) : Bool := !(a.lt && b.lt) && !(a.eq && b.eq) && !(a.gt && b.gt)

/-- Whether every pair of values that meets the first meets the second. -/
private def within (a b : Signs) : Bool :=
  (!a.lt || b.lt) && (!a.eq || b.eq) && (!a.gt || b.gt) && (a.lt != a.gt || b.lt == b.gt)

private def refutesDirect (known : Atom) (truth : Bool) (a : Atom) : Bool :=
  known.left == a.left &&
    ((known.right == a.right && if truth then disjoint known.signs a.signs else within a.signs known.signs) ||
      match known.right, a.right with
      | .is c, .is d =>
        (onlyEqual a.signs && known.signs.test d c != truth) ||
          (truth && onlyEqual known.signs && !a.signs.test c d)
      | _, _ => false)

/-- Whether a known comparison rules another out, whichever way each is written. -/
def Fact.refutes (fact : Fact) (a : Atom) : Bool :=
  refutesDirect fact.atom fact.truth a || refutesDirect fact.atom.swap fact.truth a ||
    refutesDirect fact.atom fact.truth a.swap || refutesDirect fact.atom.swap fact.truth a.swap

private theorem onlyEqual_test {s : Signs} {a b : Key} (only : onlyEqual s = true) (holds : s.test a b = true) : a = b := by
  obtain ⟨lt, eq, gt⟩ := s
  simp only [onlyEqual, Bool.and_eq_true, Bool.not_eq_true'] at only
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := only
  cases a <;> cases b <;> simp [Signs.test] at holds <;> simp_all

private theorem disjoint_sound {s t : Signs} {a b : Key} (none : disjoint s t = true) (first : s.test a b = true)
    (second : t.test a b = true) : False := by
  obtain ⟨l, e, g⟩ := s
  obtain ⟨l', e', g'⟩ := t
  cases a <;> cases b <;> simp only [Signs.test, Bool.and_eq_true] at first second <;> try contradiction
  all_goals
    repeat' split at first
    all_goals simp_all [disjoint]

private theorem within_sound {s t : Signs} {a b : Key} (all : within s t = true) (first : s.test a b = true) :
    t.test a b = true := by
  obtain ⟨l, e, g⟩ := s
  obtain ⟨l', e', g'⟩ := t
  cases a <;> cases b <;> simp only [Signs.test] at first ⊢ <;> try contradiction
  all_goals
    revert all first
    cases l <;> cases e <;> cases g <;> cases l' <;> cases e' <;> cases g' <;> simp [within] <;>
      (repeat' split) <;> (try simp_all) <;> (try omega)

private theorem refutesDirect_sound {file : File} {inputs : Env} {item : Result} {known a : Atom} {truth : Bool}
    (ruled : refutesDirect known truth a = true) (fact : known.value file inputs item = truth)
    (holds : a.value file inputs item = true) : False := by
  obtain ⟨l, s, r⟩ := known
  obtain ⟨l', t, r'⟩ := a
  simp only [refutesDirect, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at ruled
  obtain ⟨rfl, ruled⟩ := ruled
  simp only [Atom.value] at fact holds
  cases left : l.key file inputs item with
  | none => simp [left] at holds
  | some x =>
    cases right : r'.key file inputs item with
    | none => simp [left, right] at holds
    | some y =>
      simp only [left, right] at holds
      rcases ruled with ⟨rfl, ruled⟩ | ruled
      · simp only [left, right] at fact
        cases truth
        · have := within_sound (by simpa using ruled) holds
          simp [this] at fact
        · exact disjoint_sound (by simpa using ruled) fact holds
      · split at ruled <;> try contradiction
        rename_i c d
        simp only [Operand.key_is, Option.some.injEq] at right
        subst right
        simp only [left, Operand.key_is] at fact
        simp only [Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at ruled
        rcases ruled with ⟨only, differs⟩ | ⟨⟨rfl, only⟩, misses⟩
        · have same := onlyEqual_test only holds
          subst same
          exact differs fact
        · have same := onlyEqual_test only fact
          subst same
          rw [misses] at holds
          contradiction

theorem Fact.refutes_sound {file : File} {inputs : Env} {item : Result} {fact : Fact} {a : Atom} (ruled : fact.refutes a = true)
    (known : fact.Holds file inputs item) : a.value file inputs item = false := by
  cases holds : a.value file inputs item with
  | false => rfl
  | true =>
    exfalso
    have flipped := (Atom.value_swap file inputs item fact.atom).trans known
    have other := (Atom.value_swap file inputs item a).trans holds
    simp only [Fact.refutes, Bool.or_eq_true] at ruled
    rcases ruled with ((ruled | ruled) | ruled) | ruled
    · exact refutesDirect_sound ruled known holds
    · exact refutesDirect_sound ruled flipped holds
    · exact refutesDirect_sound ruled known other
    · exact refutesDirect_sound ruled flipped other

/-- The condition an item meets for the guarantee to be about it. -/
inductive Cond where
  | always
  | atom (a : Atom)
  | both (left right : Cond)
  | either (left right : Cond)

noncomputable def Cond.value (file : File) (inputs : Env) (item : Result) : Cond → Bool
  | .always => true
  | .atom a => a.value file inputs item
  | .both a b => a.value file inputs item && b.value file inputs item
  | .either a b => a.value file inputs item || b.value file inputs item

/-- Whether a comparison of two fixed values fails. -/
def Atom.never (a : Atom) : Bool :=
  match a.left, a.right with
  | .is c, .is d => !a.signs.test c d
  | _, _ => false

theorem Atom.never_sound {file : File} {inputs : Env} {item : Result} {a : Atom} (never : a.never = true) :
    a.value file inputs item = false := by
  obtain ⟨l, s, r⟩ := a
  unfold Atom.never at never
  split at never <;> try contradiction
  rename_i left right
  dsimp only at left right
  subst left right
  simpa [Atom.value, Operand.key_is] using never

/-- Whether known comparisons rule the condition out: one side of an `and`, both of an `or`. -/
def Cond.refuted (known : List Fact) : Cond → Bool
  | .always => false
  | .atom a => known.any (·.refutes a) || a.never
  | .both a b => a.refuted known || b.refuted known
  | .either a b => a.refuted known && b.refuted known

theorem Cond.refuted_sound {file : File} {inputs : Env} {item : Result} {known : List Fact}
    (facts : ∀ fact ∈ known, fact.Holds file inputs item) :
    ∀ {c : Cond}, c.refuted known = true → c.value file inputs item = false
  | .always, ruled => by simp [Cond.refuted] at ruled
  | .atom a, ruled => by
    rcases Bool.or_eq_true .. |>.mp ruled with ruled | never
    rotate_left
    · exact a.never_sound never
    obtain ⟨fact, member, ruled⟩ := List.any_eq_true.mp ruled
    exact fact.refutes_sound ruled (facts fact member)
  | .both a b, ruled => by
    simp only [Cond.refuted, Bool.or_eq_true] at ruled
    rcases ruled with ruled | ruled <;> simp [Cond.value, Cond.refuted_sound facts ruled]
  | .either a b, ruled => by
    simp only [Cond.refuted, Bool.and_eq_true] at ruled
    simp [Cond.value, Cond.refuted_sound facts ruled.1, Cond.refuted_sound facts ruled.2]

def Operand.inputs : Operand → List String
  | .input name _ => [name]
  | .call _ args _ => args.flatMap fun | .input name _ => [name] | _ => []
  | _ => []

/-- The inputs a condition reads. -/
def Cond.inputs : Cond → List String
  | .always => []
  | .atom a => a.left.inputs ++ a.right.inputs
  | .both a b | .either a b => a.inputs ++ b.inputs

/-- Whether a condition reads inputs alone, so it says the same of any item. -/
def Cond.itemless : Cond → Bool
  | .always => true
  | .atom a => sides a.left && sides a.right
  | .both a b | .either a b => a.itemless && b.itemless
where
  sides : Operand → Bool
    | .item _ => false
    | .call _ args _ => args.all fun | .item _ => false | _ => true
    | _ => true

/-! ## Reading a condition -/

def Operand.follow (parts : List Name) : Operand → Operand
  | .item before => .item (before ++ parts.map Name.text)
  | .input name before => .input name (before ++ parts.map Name.text)
  | .is key => .is key
  | .call fn args before => .call fn args (before ++ parts.map Name.text)

theorem named_text {r : Result} (parts : List Name) : r.project (named (parts.map Name.text)) = r.project parts :=
  projectNames (by simp [named, Function.comp_def])

private theorem named_append (a b : List String) : named (a ++ b) = named a ++ named b := by simp [named]

theorem project_append {r a : Result} {parts : List Name} (tail : List Name)
    (h : r.project parts = some a) : r.project (parts ++ tail) = a.project tail := by
  induction parts generalizing r with
  | nil => simp [Result.project] at h; subst r; rfl
  | cons p ps ih =>
    cases r <;> simp only [List.cons_append, Result.project] at h ⊢ <;> try contradiction
    all_goals
      repeat' split at h <;> simp_all only [↓reduceIte] <;> try contradiction
      all_goals first | rfl | apply ih; assumption

theorem follow_result {file : File} {inputs : Env} {v : Result} {o : Operand} {q : Result} (parts : List Name) (known : o.result file inputs v = some q) :
    (o.follow parts).result file inputs v = q.project parts := by
  cases o with
  | item before =>
    simp only [Operand.result, Operand.follow, named_append] at known ⊢
    rw [project_append _ known, named_text]
  | input name before =>
    simp only [Operand.result, Operand.follow, named_append] at known ⊢
    cases found : inputs.lookup name with
    | none => simp [found] at known
    | some base =>
      simp only [found, Option.bind_some] at known ⊢
      rw [project_append _ known, named_text]
  | is _ => simp [Operand.result] at known
  | call fn args before =>
    simp only [Operand.result, Operand.follow, named_append] at known ⊢
    cases found : (Arg.results inputs v args).bind (answer file fn) with
    | none => simp [found] at known
    | some base =>
      simp only [found, Option.bind_some] at known ⊢
      rw [project_append _ known, named_text]

/-- An operand a call can be given. -/
def Operand.arg : Operand → Option Arg
  | .item parts => some (.item parts)
  | .input name parts => some (.input name parts)
  | .is (.int n) => some (.number n)
  | _ => none

private theorem Operand.arg_result {file : File} {inputs : Env} {v : Result} {o : Operand} {a : Arg} {q : Result} (known : o.arg = some a)
    (gives : o.Gives file inputs v q) : a.result inputs v = some q := by
  cases o with
  | item | input => cases known; exact gives
  | is key => cases key <;> simp [Operand.arg] at known; subst known; exact congrArg some (Eq.symm gives)
  | call => simp [Operand.arg] at known

private def argsOf : List Operand → Option (List Arg)
  | [] => some []
  | o :: os =>
    match o.arg, argsOf os with
    | some a, some more => some (a :: more)
    | _, _ => none

private theorem argsOf_results {file : File} {inputs : Env} {v : Result} : ∀ {os : List Operand} {as : List Arg} {rs : List Result},
    argsOf os = some as → AllGive file inputs v os rs → Arg.results inputs v as = some rs
  | [], _, [], known, _ => by cases known; rfl
  | [], _, _ :: _, _, gives | _ :: _, _, [], _, gives => by simp [AllGive] at gives
  | o :: os, _, r :: rs, known, gives => by
    simp only [argsOf] at known
    split at known <;> try contradiction
    rename_i first later
    cases known
    simp [Arg.results, Operand.arg_result first gives.1, argsOf_results later gives.2]

/-- The arguments of a call in a guarantee: numbers, and parts of the item and of parameters. -/
def writtenArguments (file : File) (f : FnDecl) (item : String) : List Value → List String → Option (List Operand)
  | [], [] => some []
  | .number text _ :: args, _ :: types =>
    match text.toInt?, writtenArguments file f item args types with
    | some n, some more => some (.is (.int n) :: more)
    | _, _ => none
  | .path head parts :: args, type :: types =>
    if (choiceOf? file type head.text).isNone && head.text != "result" &&
        (head.text == item || f.params.any (·.name.text == head.text)) then
      (writtenArguments file f item args types).map fun more =>
        (if head.text == item then .item (parts.map Name.text) else .input head.text (parts.map Name.text)) :: more
    else none
  | _, _ => none

theorem number_key {q : Result} {n : Int} (fits : keyOf q = some (.int n)) : q = .number n := by
  cases q <;> simp [keyOf] at fits
  exact congrArg _ fits

/-- What values of a type compare as. -/
private inductive Sort' where
  | int
  | text
  | choice (type : String)
  deriving DecidableEq

private def sortOf (file : File) (type : String) : Option Sort' :=
  if intBacked file type then some .int
  else if GuardedIdentity.textBacked file type then some .text
  else match file.typeNamed? type with
    | some { body := .choices _, .. } => some (.choice type)
    | _ => none

/-- A side that is no tag, with what it compares as. -/
private def operandOf (file : File) (f : FnDecl) (item itemType : String) : Value → Option (Operand × Sort')
  | .number text _ => text.toInt?.map fun n => (.is (.int n), .int)
  | .text text _ => some (.is (.text text), .text)
  | .path head parts =>
    if head.text == item then
      ((followParts file itemType parts).bind (sortOf file)).map fun sort => (.item (parts.map Name.text), sort)
    else if head.text == "result" then none
    else ((OrderingClaim.inputType file f.params head parts).bind (sortOf file)).map fun sort =>
      (.input head.text (parts.map Name.text), sort)
  | _ => none

/-- A side that may also be a call, of a function that is no entry point. -/
private def sideFor (file : File) (f : FnDecl) (item itemType : String) : Value → Option (Operand × Sort')
  | .call fn args =>
    match file.fnNamed? fn.text with
    | none => none
    | some g =>
      if g.entry then none else
        match (writtenArguments file f item args (g.params.map (·.type.text))).bind argsOf, sortOf file g.result.text with
        | some given, some sort => some (.call fn.text given [], sort)
        | _, _ => none
  | value => operandOf file f item itemType value

/-- A tag of a type that has no parts, and that nothing is named. -/
private def tagOf (file : File) (f : FnDecl) (item type : String) : Value → Option Operand
  | .path tag [] =>
    if tag.text != item && tag.text != "result" && !f.params.any (·.name.text == tag.text) &&
        (choiceOf? file type tag.text).any (·.parts.isEmpty) then some (.is (.tag tag.text))
    else none
  | _ => none

private def atomOf (file : File) (f : FnDecl) (item itemType : String) (l : Value) (c : Comparison) (r : Value) : Option Atom :=
  match sideFor file f item itemType l, sideFor file f item itemType r with
  | some (a, .int), some (b, .int) => some ⟨a, signsOf c, b⟩
  | some (a, .text), some (b, .text) => if c = .eq || c = .ne then some ⟨a, signsOf c, b⟩ else none
  | some (a, .choice type), none =>
    if c = .eq || c = .ne then (tagOf file f item type r).map fun b => ⟨a, signsOf c, b⟩ else none
  | none, some (b, .choice type) =>
    if c = .eq || c = .ne then (tagOf file f item type l).map fun a => ⟨a, signsOf c, b⟩ else none
  | _, _ => none

/-- A part of a tag compared with the value written for it. -/
private def partAtom (file : File) (f : FnDecl) (item itemType : String) (o : Operand) (c : Comparison) (p : PartDecl)
    (value : Value) : Option Atom :=
  match sortOf file p.type.text, operandOf file f item itemType value with
  | some (.choice type), _ => (tagOf file f item type value).map fun b => ⟨o.follow [p.name], signsOf c, b⟩
  | some .int, some (b, .int) | some .text, some (b, .text) => some ⟨o.follow [p.name], signsOf c, b⟩
  | _, _ => none

private def partAtoms (file : File) (f : FnDecl) (item itemType : String) (o : Operand) (c : Comparison) :
    List PartDecl → List (Name × Value) → Option (List Atom)
  | [], [] => some []
  | p :: ps, (name, value) :: rest =>
    if name.text == p.name.text && !ps.any (·.name.text == p.name.text) then
      match partAtom file f item itemType o c p value, partAtoms file f item itemType o c ps rest with
      | some a, some more => some (a :: more)
      | _, _ => none
    else none
  | _, _ => none

/-- `row.target == partOf(launch = id)`: the tag is that one, and each part is its value. -/
private def taggedOf (file : File) (f : FnDecl) (item itemType : String) (l : Value) (c : Comparison) (r : Value) :
    Option Cond :=
  match sideFor file f item itemType l, r with
  | some (o, .choice type), .tag tag fields =>
    match choiceOf? file type tag.text with
    | none => none
    | some choice =>
      match partAtoms file f item itemType o c choice.parts fields with
      | none => none
      | some atoms =>
        let whole := Cond.atom ⟨o, signsOf c, .is (.tag tag.text)⟩
        match c with
        | .eq => some (atoms.foldr (fun a rest => .both (.atom a) rest) whole)
        | .ne => some (atoms.foldr (fun a rest => .either (.atom a) rest) whole)
        | _ => none
  | _, _ => none

/-- A written condition as comparisons of parts of the item, the inputs and fixed values. -/
def condOf (file : File) (f : FnDecl) (item itemType : String) : Condition → Option Cond
  | .compare l c r =>
    match atomOf file f item itemType l c r with
    | some a => some (.atom a)
    | none =>
      match taggedOf file f item itemType l c r with
      | some cond => some cond
      | none => taggedOf file f item itemType r c l
  | .both a b => do return .both (← condOf file f item itemType a) (← condOf file f item itemType b)
  | .either a b => do return .either (← condOf file f item itemType a) (← condOf file f item itemType b)

/-- What a value compares as fits its kind. -/
private def Fits (file : File) : Sort' → Result → Prop
  | .int, r => ∃ n, r = .number n
  | .text, r => ∃ s, r = .text s
  | .choice type, r => ∃ tag fields, r = .tag tag fields ∧ HasShape file r type

private theorem sortOf_sound {file : File} {type : String} {sort : Sort'} {r : Result}
    (known : sortOf file type = some sort) (shape : HasShape file r type) : Fits file sort r := by
  unfold sortOf at known
  split at known
  · cases known; exact integerShape (by assumption) shape
  split at known
  · cases known; exact GuardedIdentity.textShape (by assumption) shape
  split at known <;> try contradiction
  rename_i found
  cases known
  cases shape with
  | tag named body chosen parts => exact ⟨_, _, rfl, .tag named body chosen parts⟩
  | range item _ _ _ => simp [File.rangeItem?, found] at item
  | number named body _ | decimal named body _ | text named body _ | parts named body _ | list named body _ _ _ =>
    rw [found] at named; cases named; simp at body

variable {file : File} {f : FnDecl} {item itemType : String} {args : List Result} {v : Result}

/-- An environment a condition is read in: the item, and the parameters. A guarantee about
no list has its result as the item. -/
structure Reads (f : FnDecl) (item : String) (args : List Result) (v : Result) (env : Env) : Prop where
  here : env.lookup item = some v
  other : ∀ name, name ≠ item → name ≠ "result" → env.lookup name = (bindParams f.params args).lookup name

theorem Reads.each (f : FnDecl) (item : String) (args : List Result) (r v : Result) :
    Reads f item args v ((item, v) :: ("result", r) :: bindParams f.params args) :=
  ⟨by simp, fun _ notItem notResult => by
    simp [List.lookup_cons, beq_eq_false_iff_ne.mpr notItem, beq_eq_false_iff_ne.mpr notResult]⟩

theorem Reads.whole (f : FnDecl) (args : List Result) (r : Result) :
    Reads f "result" args r (("result", r) :: bindParams f.params args) :=
  ⟨by simp, fun _ notResult _ => by simp [List.lookup_cons, beq_eq_false_iff_ne.mpr notResult]⟩

/-- A parameter with an argument is bound. -/
private theorem boundParam {name : String} : ∀ {params : List ParamDecl} {values : List Result},
    params.length ≤ values.length → params.any (·.name.text == name) = true →
    ((bindParams params values).lookup name).isSome = true
  | [], _, _, known => by simp at known
  | _ :: _, [], few, _ => by simp at few
  | p :: ps, _ :: values, few, known => by
    simp only [bindParams, List.lookup_cons]
    split
    · rfl
    · rename_i other
      have other : (p.name.text == name) = false := by simpa [BEq.comm] using other
      simp only [List.any_cons, other, Bool.false_or] at known
      exact boundParam (by simpa using few) known

/-- The arguments a guarantee writes are what its operands lead to. -/
theorem writtenArguments_sound {file : File} {f : FnDecl} {item : String} {args : List Result} {env : Env}
    (reads : Reads f item args v env) (count : args.length = f.params.length) :
    ∀ {written : List Value} {types : List String} {os : List Operand} {rs : List Result},
      writtenArguments file f item written types = some os →
      SourceEvaluatesArgs file true env written types rs →
      AllGive file (bindParams f.params args) v os rs
  | [], [], _, _, known, .nil => by cases known; trivial
  | .number text _ :: _, _ :: _, _, _, known, .cons first rest => by
    simp only [writtenArguments] at known
    split at known <;> try contradiction
    rename_i n more digits later
    cases known
    cases first
    refine ⟨?_, writtenArguments_sound reads count later rest⟩
    have read : text.toInt! = n := by
      unfold String.toInt! String.Slice.toInt!
      unfold String.toInt? at digits
      rw [digits]
    exact congrArg Result.number read
  | .path head parts :: _, type :: _, _, _, known, .cons first rest => by
    simp only [writtenArguments] at known
    split at known <;> try contradiction
    rename_i eligible
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, bne_iff_ne, Bool.or_eq_true] at eligible
    obtain ⟨⟨untagged, notResult⟩, bound⟩ := eligible
    obtain ⟨more, later, rfl⟩ := Option.map_eq_some_iff.mp known
    refine ⟨?_, writtenArguments_sound reads count later rest⟩
    cases first with
    | tagAlone isTag => simp [isTag] at untagged
    | param _ actual projected _ =>
      by_cases same : head.text = item
      · rw [same, reads.here] at actual
        cases actual
        simp [Operand.Gives, Operand.result, same, named_text, projected]
      · rw [reads.other _ same notResult] at actual
        simp [Operand.Gives, Operand.result, same, named_text, actual, projected]
    | value _ missing _ _ _ _ =>
      exfalso
      by_cases same : head.text = item
      · simp [same, reads.here] at missing
      · rw [reads.other _ same notResult] at missing
        have known : f.params.any (·.name.text == head.text) = true := by simpa [same] using bound
        have some := boundParam (values := args) (by omega) known
        simp [missing] at some
  | [], _ :: _, _, _, known, _ => by simp [writtenArguments] at known

private theorem operandOf_sound {env : Env} (reads : Reads f item args v env) (listOK : ListOK file) (shapes : ShapeArgs file args f.params)
    (shape : HasShape file v itemType) {value : Value} {o : Operand} {sort : Sort'}
    (known : operandOf file f item itemType value = some (o, sort)) :
    ∃ q, claimValue file env value = some (.ofResult q) ∧
      o.key file (bindParams f.params args) v = keyOf q ∧ Fits file sort q ∧
        ((∃ key, o = .is key ∧ ∀ type, sort ≠ .choice type) ∨ o.result file (bindParams f.params args) v = some q) := by
  unfold operandOf at known
  split at known
  · rename_i text _
    cases digits : text.toInt? <;> simp [digits] at known
    obtain ⟨rfl, rfl⟩ := known
    exact ⟨.number _, by simp [claimValue, digits, ClaimValue.ofResult], rfl, ⟨_, rfl⟩, .inl ⟨_, rfl, by simp⟩⟩
  · simp only [Option.some.injEq, Prod.mk.injEq] at known
    obtain ⟨rfl, rfl⟩ := known
    exact ⟨.text _, by simp [claimValue, ClaimValue.ofResult], rfl, ⟨_, rfl⟩, .inl ⟨_, rfl, by simp⟩⟩
  · rename_i head parts
    split at known
    · rename_i same
      cases follow : followParts file itemType parts <;> simp [follow] at known
      obtain ⟨sorted, rfl⟩ := known
      obtain ⟨q, projected, partShape⟩ := project_shape file listOK parts v _ _ shape follow
      simp only [beq_iff_eq] at same
      exact ⟨q, by simp [claimValue, same, reads.here, projected],
        by simp [Operand.key, Operand.result, named_text, projected], sortOf_sound sorted partShape, .inr (by simp [Operand.result, named_text, projected])⟩
    · rename_i other
      split at known <;> try contradiction
      rename_i notResult
      unfold OrderingClaim.inputType at known
      cases found : f.params.find? (·.name.text == head.text) with
      | none => simp [found] at known
      | some param =>
        simp only [found, Option.bind_eq_bind, Option.bind_some] at known
        obtain ⟨root, seen, shaped⟩ := shapedParameter shapes found
        cases follow : followParts file param.type.text parts <;> simp [follow] at known
        obtain ⟨sorted, rfl⟩ := known
        obtain ⟨q, projected, partShape⟩ := project_shape file listOK parts root _ _ shaped follow
        have bound := (reads.other head.text (by simpa using other) (by simpa using notResult)).trans seen
        exact ⟨q, by simp [claimValue, bound, projected],
          by simp [Operand.key, Operand.result, named_text, seen, projected], sortOf_sound sorted partShape,
          .inr (by simp [Operand.result, named_text, seen, projected])⟩
  · contradiction

/-- A call written on a side of a comparison gives a value of its function's type. Every call of
a program returns; this asks that the evaluator reaches its answer within `claimFuel`. -/
def SideAnswers (file : File) (env : Env) (value : Value) : Prop :=
  ∀ fn args g, value = .call fn args → file.fnNamed? fn.text = some g →
    ∃ q, claimValue file env value = some (.ofResult q) ∧ HasShape file q g.result.text

/-- Each call in a condition does. -/
def ConditionAnswers (file : File) (env : Env) (condition : Condition) : Prop :=
  ∀ left comparison right, (left, comparison, right) ∈ condition.comparisons →
    SideAnswers file env left ∧ SideAnswers file env right

private theorem ofResult_inj {a b : Result} (same : ClaimValue.ofResult a = .ofResult b) : a = b := by
  cases a <;> cases b <;> simp_all [ClaimValue.ofResult]

private theorem shapedCount {file : File} : ∀ {args : List Result} {params : List ParamDecl},
    ShapeArgs file args params → args.length = params.length
  | _, _, .nil => rfl
  | _, _, .cons _ rest => by simp [shapedCount rest]

private theorem sideFor_sound {env : Env} (reads : Reads f item args v env) (listOK : ListOK file) (nsd : NoStoredDefinedOps file)
    (shapes : ShapeArgs file args f.params) (shape : HasShape file v itemType) {value : Value} {o : Operand} {sort : Sort'}
    (answers : SideAnswers file env value) (known : sideFor file f item itemType value = some (o, sort)) :
    ∃ q, claimValue file env value = some (.ofResult q) ∧
      o.key file (bindParams f.params args) v = keyOf q ∧ Fits file sort q ∧
        ((∃ key, o = .is key ∧ ∀ type, sort ≠ .choice type) ∨ o.result file (bindParams f.params args) v = some q) := by
  unfold sideFor at known
  split at known
  · rename_i fn written
    split at known <;> try contradiction
    rename_i g named
    split at known <;> try contradiction
    split at known <;> try contradiction
    rename_i as sort' passed sorted
    cases known
    obtain ⟨q, value, shaped⟩ := answers fn written g rfl named
    obtain ⟨os, operands, given⟩ := Option.bind_eq_some_iff.mp passed
    have result : (Operand.call fn.text as []).result file (bindParams f.params args) v = some q := by
      have ran := value
      simp only [claimValue, Option.map_eq_some_iff] at ran
      obtain ⟨q', ran, same⟩ := ran
      cases ofResult_inj same
      cases evalSourceValue_sound file true _ _ _ _ _ ran with
      | call named' evaluated body =>
        rw [named] at named'
        cases named'
        have results := argsOf_results given (writtenArguments_sound reads (shapedCount shapes) operands evaluated)
        simp [Operand.result, results, answer_eq nsd named body, named, EachCondition.named, Result.project]
    exact ⟨q, value, by simp only [Operand.key, result, Option.bind_some], sortOf_sound sorted shaped, .inr result⟩
  · exact operandOf_sound reads listOK shapes shape known

private theorem unbound {name : String} : ∀ {params : List ParamDecl} {args : List Result},
    params.any (·.name.text == name) = false → (bindParams params args).lookup name = none
  | [], _, _ => by simp [bindParams]
  | _ :: _, [], _ => by simp [bindParams]
  | p :: ps, a :: as, free => by
    simp only [List.any_cons, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at free
    simp [bindParams, List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm free.1), unbound (args := as) free.2]

private theorem tagOf_sound {env : Env} (reads : Reads f item args v env) {type : String} {value : Value} {o : Operand}
    (known : tagOf file f item type value = some o) :
    ∃ tag choice, claimValue file env value = some (.other (.tag tag [])) ∧
      o = .is (.tag tag) ∧ choiceOf? file type tag = some choice ∧ choice.parts = [] := by
  unfold tagOf at known
  split at known <;> try contradiction
  rename_i tag
  split at known <;> try contradiction
  rename_i eligible
  cases known
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at eligible
  obtain ⟨⟨⟨notItem, notResult⟩, free⟩, plain⟩ := eligible
  cases found : choiceOf? file type tag.text <;> simp [found] at plain
  exact ⟨tag.text, _, by simp [claimValue, reads.other _ notItem notResult, unbound free], rfl, found, plain⟩

/-- Equal tags of a choice without parts are equal values. -/
private theorem plainTag {type tag : String} {choice : ChoiceDecl} {fields : List (String × Result)}
    (found : choiceOf? file type tag = some choice) (plain : choice.parts = [])
    (shape : HasShape file (.tag tag fields) type) : fields = [] := by
  cases shape with
  | tag named body chosen parts =>
    rename_i t choices _
    obtain ⟨_, _, _⟩ := t
    simp only at body
    subst body
    simp only [choiceOf?, named, Match.choiceFor] at found
    rw [chosen] at found
    cases found
    rw [plain] at parts
    cases parts
    rfl

/-- The value of a choice without parts is its name alone. -/
theorem fieldsNone {type tag name : String} {fields : List (String × Result)}
    (plain : (choiceOf? file type name).any (·.parts.isEmpty) = true) (shape : HasShape file (.tag tag fields) type)
    (same : tag = name) : fields = [] := by
  subst same
  obtain ⟨choice, found, none⟩ := (Option.any_eq_true ..).mp plain
  exact plainTag found (List.isEmpty_iff.mp none) shape

private theorem compare_text (c : Comparison) (only : (decide (c = .eq) || decide (c = .ne)) = true) (a b : String) :
    compareClaim c (.other (.text a)) (.other (.text b)) = some ((signsOf c).test (.text a) (.text b)) := by
  cases c <;> simp at only <;> by_cases h : a = b <;> simp [compareClaim, signsOf, Signs.test, h]

private theorem compare_int (c : Comparison) (a b : Int) :
    compareClaim c (.int a) (.int b) = some ((signsOf c).test (.int a) (.int b)) := by
  cases c <;> simp only [compareClaim, signsOf, Signs.test, Option.some.injEq] <;> repeat' split
  all_goals simp <;> omega

private theorem atomOf_sound {env : Env} (reads : Reads f item args v env) (listOK : ListOK file) (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args f.params)
    (shape : HasShape file v itemType) {left right : Value} {c : Comparison} {a : Atom}
    (answers : SideAnswers file env left ∧ SideAnswers file env right)
    (known : atomOf file f item itemType left c right = some a) :
    conditionValue file env (.compare left c right) = some (a.value file (bindParams f.params args) v) := by
  unfold atomOf at known
  split at known
  · rename_i first second
    cases known
    obtain ⟨p, leftValue, leftKey, ⟨x, rfl⟩, _⟩ := sideFor_sound reads listOK nsd shapes shape answers.1 first
    obtain ⟨q, rightValue, rightKey, ⟨y, rfl⟩, _⟩ := sideFor_sound reads listOK nsd shapes shape answers.2 second
    simp [conditionValue, leftValue, rightValue, Atom.value, leftKey, rightKey, keyOf, ClaimValue.ofResult, compare_int]
  · rename_i first second
    split at known <;> try contradiction
    rename_i only
    cases known
    obtain ⟨p, leftValue, leftKey, ⟨x, rfl⟩, _⟩ := sideFor_sound reads listOK nsd shapes shape answers.1 first
    obtain ⟨q, rightValue, rightKey, ⟨y, rfl⟩, _⟩ := sideFor_sound reads listOK nsd shapes shape answers.2 second
    simp [conditionValue, leftValue, rightValue, Atom.value, leftKey, rightKey, keyOf, ClaimValue.ofResult, compare_text _ only]
  · rename_i first _
    split at known <;> try contradiction
    rename_i only
    obtain ⟨b, second, rfl⟩ := Option.map_eq_some_iff.mp known
    obtain ⟨p, leftValue, leftKey, ⟨tag, fields, rfl, tagShape⟩, _⟩ := sideFor_sound reads listOK nsd shapes shape answers.1 first
    obtain ⟨name, choice, rightValue, rfl, found, plain⟩ := tagOf_sound reads second
    by_cases same : tag = name
    · subst same
      cases plainTag found plain tagShape
      cases c <;> simp at only <;> simp [conditionValue, leftValue, rightValue, Atom.value, leftKey, Operand.key_is, keyOf,
        ClaimValue.ofResult, compareClaim, signsOf, Signs.test]
    · cases c <;> simp at only <;> simp [conditionValue, leftValue, rightValue, Atom.value, leftKey, Operand.key_is, keyOf,
        ClaimValue.ofResult, compareClaim, signsOf, Signs.test, same]
  · rename_i _ second
    split at known <;> try contradiction
    rename_i only
    obtain ⟨b, first, rfl⟩ := Option.map_eq_some_iff.mp known
    obtain ⟨p, rightValue, rightKey, ⟨tag, fields, rfl, tagShape⟩, _⟩ := sideFor_sound reads listOK nsd shapes shape answers.2 second
    obtain ⟨name, choice, leftValue, rfl, found, plain⟩ := tagOf_sound reads first
    by_cases same : name = tag
    · subst same
      cases plainTag found plain tagShape
      cases c <;> simp at only <;> simp [conditionValue, leftValue, rightValue, Atom.value, rightKey, Operand.key_is, keyOf,
        ClaimValue.ofResult, compareClaim, signsOf, Signs.test]
    · cases c <;> simp at only <;> simp [conditionValue, leftValue, rightValue, Atom.value, rightKey, Operand.key_is, keyOf,
        ClaimValue.ofResult, compareClaim, signsOf, Signs.test, same]
  · contradiction

private theorem partAtom_value {env : Env} (reads : Reads f item args v env) (listOK : ListOK file) (shapes : ShapeArgs file args f.params)
    (shape : HasShape file v itemType) {o : Operand} {c : Comparison} {p : PartDecl} {value : Value} {a : Atom}
    (known : partAtom file f item itemType o c p value = some a) :
    ∃ b, claimValue file env value = some b ∧
      ∀ q, (o.follow [p.name]).result file (bindParams f.params args) v = some q → HasShape file q p.type.text →
        (c = .eq → a.value file (bindParams f.params args) v = decide (q = b.toResult)) ∧
        (c = .ne → a.value file (bindParams f.params args) v = !decide (q = b.toResult)) := by
  have keyed : ∀ {o : Operand} {q}, o.result file (bindParams f.params args) v = some q →
      o.key file (bindParams f.params args) v = keyOf q := by
    intro o q known
    cases o <;> simp_all [Operand.key, Operand.result]
  unfold partAtom at known
  split at known
  · rename_i type _ sorted
    obtain ⟨b, tagged, rfl⟩ := Option.map_eq_some_iff.mp known
    obtain ⟨name, choice, written, rfl, found, plain⟩ := tagOf_sound reads tagged
    refine ⟨_, written, fun q read partShape => ?_⟩
    obtain ⟨tag, fields, rfl, tagShape⟩ := sortOf_sound sorted partShape
    by_cases same : tag = name
    · subst same
      cases plainTag found plain tagShape
      constructor <;> rintro rfl <;>
        simp [Atom.value, keyed read, Operand.key_is, keyOf, signsOf, Signs.test, ClaimValue.toResult]
    · constructor <;> rintro rfl <;>
        simp [Atom.value, keyed read, Operand.key_is, keyOf, signsOf, Signs.test, ClaimValue.toResult, same]
  · rename_i b sorted side
    cases known
    obtain ⟨w, written, key, ⟨n, rfl⟩, _⟩ := operandOf_sound reads listOK shapes shape side
    refine ⟨_, written, fun q read partShape => ?_⟩
    obtain ⟨m, rfl⟩ := sortOf_sound sorted partShape
    constructor <;> rintro rfl <;>
      simp only [Atom.value, keyed read, key, keyOf, signsOf, Signs.test, ClaimValue.ofResult, ClaimValue.toResult] <;>
      (repeat' split) <;> simp <;> omega
  · rename_i b sorted side
    cases known
    obtain ⟨w, written, key, ⟨n, rfl⟩, _⟩ := operandOf_sound reads listOK shapes shape side
    refine ⟨_, written, fun q read partShape => ?_⟩
    obtain ⟨m, rfl⟩ := sortOf_sound sorted partShape
    by_cases same : m = n <;> constructor <;> rintro rfl <;>
      simp [Atom.value, keyed read, key, keyOf, signsOf, Signs.test, ClaimValue.ofResult, ClaimValue.toResult, same]
  · contradiction

private theorem partAtoms_value {env : Env} (reads : Reads f item args v env) (listOK : ListOK file) (shapes : ShapeArgs file args f.params)
    (shape : HasShape file v itemType) {o : Operand} {c : Comparison} :
    ∀ {ps : List PartDecl} {written : List (Name × Value)} {atoms : List Atom},
      partAtoms file f item itemType o c ps written = some atoms →
      ∃ rs, claimFields file env written = some rs ∧ (rs = [] ↔ ps = []) ∧
        ∀ fields, ShapeParts file fields ps →
          (∀ p ∈ ps, (o.follow [p.name]).result file (bindParams f.params args) v = fields.lookup p.name.text) →
          (c = .eq → atoms.all (·.value file (bindParams f.params args) v) = decide (fields = rs)) ∧
          (c = .ne → atoms.any (·.value file (bindParams f.params args) v) = !decide (fields = rs))
  | [], [], _, known => by
    cases known
    refine ⟨[], by simp [claimFields], by simp, fun fields parts _ => ?_⟩
    cases parts
    simp
  | [], _ :: _, _, known => by simp [partAtoms] at known
  | _ :: _, [], _, known => by simp [partAtoms] at known
  | p :: ps, (name, value) :: rest, _, known => by
    simp only [partAtoms] at known
    split at known <;> try contradiction
    rename_i named
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_false] at named
    split at known <;> try contradiction
    rename_i a more first later
    cases known
    obtain ⟨b, value, compared⟩ := partAtom_value reads listOK shapes shape first
    obtain ⟨rs, values, _, others⟩ := partAtoms_value reads listOK shapes shape later
    refine ⟨(name.text, b.toResult) :: rs, by simp [claimFields, value, values], by simp, fun fields parts reads => ?_⟩
    cases parts with
    | cons same head tail =>
      rename_i q fields
      subst same
      have here := compared q ((reads p (by simp)).trans (by simp)) head
      have there := others fields tail (by
        intro other member
        rw [reads other (by simp [member])]
        simp [List.lookup_cons, beq_eq_false_iff_ne.mpr (named.2 other member)])
      constructor <;> rintro rfl
      · simp [here.1 rfl, there.1 rfl, named.1]
      · simp [here.2 rfl, there.2 rfl, named.1, Bool.not_and]

private theorem allOf (file : File) (inputs : Env) (item : Result) (last : Cond) : ∀ atoms : List Atom,
    (atoms.foldr (fun a rest => Cond.both (.atom a) rest) last).value file inputs item =
      (atoms.all (·.value file inputs item) && last.value file inputs item)
  | [] => by simp
  | a :: rest => by simp [Cond.value, allOf file inputs item last rest, Bool.and_assoc]

private theorem anyOf (file : File) (inputs : Env) (item : Result) (last : Cond) : ∀ atoms : List Atom,
    (atoms.foldr (fun a rest => Cond.either (.atom a) rest) last).value file inputs item =
      (atoms.any (·.value file inputs item) || last.value file inputs item)
  | [] => by simp
  | a :: rest => by simp [Cond.value, anyOf file inputs item last rest, Bool.or_assoc]

private theorem taggedOf_sound {env : Env} (reads : Reads f item args v env) (listOK : ListOK file) (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args f.params)
    (shape : HasShape file v itemType) {left right : Value} {c : Comparison} {cond : Cond}
    (answers : SideAnswers file env left)
    (known : taggedOf file f item itemType left c right = some cond) :
    conditionValue file env (.compare left c right) =
        some (cond.value file (bindParams f.params args) v) ∧
      conditionValue file env (.compare right c left) =
        some (cond.value file (bindParams f.params args) v) := by
  unfold taggedOf at known
  split at known <;> try contradiction
  rename_i o type name written side
  split at known <;> try contradiction
  rename_i choice found
  split at known <;> try contradiction
  rename_i atoms parts
  obtain ⟨q, leftValue, key, ⟨tag, fields, rfl, tagShape⟩, result⟩ := sideFor_sound reads listOK nsd shapes shape answers side
  have result : o.result file (bindParams f.params args) v = some (.tag tag fields) := by
    rcases result with ⟨_, _, other⟩ | result
    · exact absurd rfl (other type)
    · exact result
  obtain ⟨rs, values, empty, compared⟩ := partAtoms_value reads listOK shapes shape parts
  have rightValue : claimValue file env (.tag name written) = some (.other (.tag name.text rs)) := by
    simp [claimValue, values]
  by_cases same : tag = name.text
  · subst same
    have declared : ShapeParts file fields choice.parts := by
      cases tagShape with
      | tag named body chosen parts =>
        rename_i t choices _
        obtain ⟨_, _, _⟩ := t
        simp only at body
        subst body
        simp only [choiceOf?, named, Match.choiceFor] at found
        rw [chosen] at found
        cases found
        exact parts
    have truth := compared fields declared (by
      intro p _
      rw [follow_result [p.name] result]
      simp only [Result.project]
      cases fields.lookup p.name.text <;> rfl)
    have both : fields = [] ↔ rs = [] := by
      rw [empty]
      generalize choice.parts = declaredParts at declared
      cases declared <;> simp
    split at known <;> try contradiction
    · cases known
      rw [allOf, truth.1 rfl]
      by_cases eq : fields = rs <;>
        simp [conditionValue, leftValue, rightValue, ClaimValue.ofResult, compareClaim, sameValue_tag both, sameValue_tag both.symm, eq, eq_comm (a := rs),
          Cond.value, Atom.value, key, keyOf, Operand.key_is, signsOf, Signs.test]
    · cases known
      rw [anyOf, truth.2 rfl]
      by_cases eq : fields = rs <;>
        simp [conditionValue, leftValue, rightValue, ClaimValue.ofResult, compareClaim, sameValue_tag both, sameValue_tag both.symm, eq, eq_comm (a := rs),
          Cond.value, Atom.value, key, keyOf, Operand.key_is, signsOf, Signs.test]
  · split at known <;> try contradiction
    all_goals
      cases known
      simp [conditionValue, leftValue, rightValue, ClaimValue.ofResult, compareClaim, allOf, anyOf, same, sameValue_apart (Ne.symm same),
        Cond.value, Atom.value, key, keyOf, Operand.key_is, signsOf, Signs.test]

/-- A condition read here always has an answer, and it is the one the claim gives. -/
theorem condOf_sound {env : Env} (reads : Reads f item args v env) (listOK : ListOK file) (nsd : NoStoredDefinedOps file) (shapes : ShapeArgs file args f.params) (shape : HasShape file v itemType) :
    ∀ {condition : Condition} {c : Cond}, ConditionAnswers file env condition → condOf file f item itemType condition = some c →
      conditionValue file env condition =
        some (c.value file (bindParams f.params args) v)
  | .compare l c r, _, answers, known => by
    have answers := answers l c r (by simp [Condition.comparisons])
    simp only [condOf] at known
    split at known
    · rename_i read
      cases known
      exact atomOf_sound reads listOK nsd shapes shape answers read
    · split at known
      · rename_i read
        cases known
        exact (taggedOf_sound reads listOK nsd shapes shape answers.1 read).1
      · exact (taggedOf_sound reads listOK nsd shapes shape answers.2 known).2
  | .both a b, _, answers, known => by
    have left : ConditionAnswers file env a := fun l c r member => answers l c r (by simp [Condition.comparisons, member])
    have right : ConditionAnswers file env b := fun l c r member => answers l c r (by simp [Condition.comparisons, member])
    simp only [condOf, Option.bind_eq_bind, Option.pure_def] at known
    obtain ⟨x, first, known⟩ := Option.bind_eq_some_iff.mp known
    obtain ⟨y, second, known⟩ := Option.bind_eq_some_iff.mp known
    cases known
    simp [conditionValue, condOf_sound reads listOK nsd shapes shape left first, condOf_sound reads listOK nsd shapes shape right second, Cond.value]
  | .either a b, _, answers, known => by
    have left : ConditionAnswers file env a := fun l c r member => answers l c r (by simp [Condition.comparisons, member])
    have right : ConditionAnswers file env b := fun l c r member => answers l c r (by simp [Condition.comparisons, member])
    simp only [condOf, Option.bind_eq_bind, Option.pure_def] at known
    obtain ⟨x, first, known⟩ := Option.bind_eq_some_iff.mp known
    obtain ⟨y, second, known⟩ := Option.bind_eq_some_iff.mp known
    cases known
    simp [conditionValue, condOf_sound reads listOK nsd shapes shape left first, condOf_sound reads listOK nsd shapes shape right second, Cond.value]

/-! ## What a branch says -/

/-- The names a turn can read, each with the part of the item or of an input it holds. -/
abbrev Names := List (String × Operand)

/-- Each name holds what its operand leads to, in a file where a call has one value. -/
def Names.Hold (names : Names) (file : File) (inputs env : Env) (item : Result) : Prop :=
  NoStoredDefinedOps file ∧ ∀ name operand, (name, operand) ∈ names → ∃ q, env.lookup name = some q ∧ operand.result file inputs item = some q

/-- A name's part, a tag, or a fixed value, written where `type` is expected. -/
private def pathOf (file : File) (names : Names) (type : String) : Value → Option Operand
  | .number text _ => some (.is (.int text.toInt!))
  | .text text _ => some (.is (.text text))
  | .path head parts =>
    if parts.isEmpty && (choiceOf? file type head.text).isSome then some (.is (.tag head.text))
    else (names.find? (·.1 == head.text)).map fun known => known.2.follow parts
  | _ => none

private def pathsOf (file : File) (names : Names) : List String → List Value → Option (List Arg)
  | [], [] => some []
  | type :: types, arg :: args =>
    match (pathOf file names type arg).bind Operand.arg, pathsOf file names types args with
    | some a, some more => some (a :: more)
    | _, _ => none
  | _, _ => none

/-- A call given parts of the item and of inputs, and numbers. -/
private def callOf (file : File) (names : Names) (value : Value) : Option Operand :=
  match Relations.callParts value with
  | none => none
  | some (key, args) =>
    match file.fnNamed? key with
    | none => none
    | some g => (pathsOf file names (Relations.callTypes g value) args).map fun given => .call key given []

/-- A side of a branch's comparison, or an argument, written where `type` is expected. -/
def sideOf (file : File) (names : Names) (type : String) (value : Value) : Option Operand :=
  match pathOf file names type value with
  | some o => some o
  | none => callOf file names value

/-- What a comparison that came out as `truth` says. -/
def branchFact (file : File) (names : Names) (op : Op) (type : String) (left right : Value) (truth : Bool) : List Fact :=
  match sideOf file names type left, signsOfOp op, sideOf file names type right with
  | some l, some signs, some r => [⟨⟨l, signs, r⟩, truth⟩]
  | _, _, _ => []

/-- What is known where one of several ways led: the facts of each way. -/
abbrev Ways := List (List Fact)

def Ways.Hold (ways : Ways) (file : File) (inputs : Env) (item : Result) : Prop :=
  ∃ facts ∈ ways, ∀ fact ∈ facts, fact.Holds file inputs item

/-- What is known where both are. -/
def Ways.both (first second : Ways) : Ways := first.flatMap fun a => second.map (a ++ ·)

def Ways.refute (ways : Ways) (cond : Cond) : Bool := ways.all cond.refuted

/-- The ways a branch is taken. A condition joined with `and` and `or` is an `if` whose
value is compared with `0` (`IfCondition.choose`), so its own branches are followed. -/
def branchWays (file : File) (names : Names) : Nat → Op → String → Value → Value → Bool → Ways
  | 0, _, _, _, _, _ => [[]]
  | _ + 1, .greater, _, .number a _, .number b _, truth =>
    if decide (a.toInt! > b.toInt!) = truth then [[]] else []
  | fuel + 1, .greater, type, .ifValue op left right operandType ⟨yesSteps, yes⟩ ⟨noSteps, no⟩ _, .number b at_, truth =>
    if (yesSteps.getD []).isEmpty && (noSteps.getD []).isEmpty then
      Ways.both (branchWays file names fuel op.op operandType left right true)
          (branchWays file names fuel .greater type yes (.number b at_) truth) ++
        Ways.both (branchWays file names fuel op.op operandType left right false)
          (branchWays file names fuel .greater type no (.number b at_) truth)
    else [[]]
  | _ + 1, op, type, left, right, truth => [branchFact file names op type left right truth]

/-- What an arm of a `match` knows. -/
def armFact (names : Names) (subject tag : String) : List Fact :=
  match names.find? (·.1 == subject) with
  | some (_, operand) => [⟨⟨operand, signsOf .eq, .is (.tag tag)⟩, true⟩]
  | none => []

/-- The names after a local is given a value: it stands for the part it was given. -/
def Names.bind (names : Names) (file : File) (n : String) (type : String) (value : Value) : Names :=
  let rest := names.filter (·.1 != n)
  match value with
  | .path head parts =>
    if (choiceOf? file type head.text).isSome then rest
    else match names.find? (·.1 == head.text) with
      | some (_, operand) => (n, operand.follow parts) :: rest
      | none => rest
  | value =>
    match callOf file names value with
    | some operand => (n, operand) :: rest
    | none => rest

variable {inputs env : Env} {names : Names}

theorem result_key {o : Operand} {q : Result} (known : o.result file inputs v = some q) : o.key file inputs v = keyOf q := by
  cases o <;> simp_all [Operand.key, Operand.result]

private theorem heldName (held : names.Hold file inputs env v) {name : String} {found : String × Operand}
    (known : names.find? (·.1 == name) = some found) : ∃ q, env.lookup name = some q ∧ found.2.result file inputs v = some q := by
  have same : found.1 = name := by simpa using List.find?_some known
  exact same ▸ held.2 found.1 found.2 (List.mem_of_find?_eq_some known)

private theorem pathOf_result (held : names.Hold file inputs env v) {type : String} {value : Value} {o : Operand} {q : Result}
    (known : pathOf file names type value = some o) (ev : SourceEvaluates file true env value type q) :
    (∃ key, o = .is key ∧ keyOf q = some key) ∨ o.result file inputs v = some q := by
  unfold pathOf at known
  split at known
  · cases known; cases ev; exact .inl ⟨_, rfl, rfl⟩
  · cases known; cases ev; exact .inl ⟨_, rfl, rfl⟩
  · rename_i head parts
    split at known
    · rename_i tagged
      cases known
      simp only [Bool.and_eq_true, List.isEmpty_iff] at tagged
      obtain ⟨rfl, isTag⟩ := tagged
      cases ev with
      | tagAlone _ => exact .inl ⟨_, rfl, rfl⟩
      | param free _ _ _ => simp [free rfl] at isTag
      | value free _ _ _ _ _ => simp [free rfl] at isTag
    · rename_i untagged
      obtain ⟨found, seen, rfl⟩ := Option.map_eq_some_iff.mp known
      obtain ⟨base, lookup, result⟩ := heldName held seen
      cases ev with
      | tagAlone isTag => simp [isTag] at untagged
      | param _ actual projected _ =>
        rw [lookup] at actual; cases actual
        exact .inr ((follow_result parts result).trans projected)
      | value _ missing _ _ _ _ => rw [lookup] at missing; contradiction
  · contradiction

private theorem pathOf_arg (held : names.Hold file inputs env v) {type : String} {value : Value} {o : Operand} {a : Arg} {q : Result}
    (known : pathOf file names type value = some o) (arg : o.arg = some a) (ev : SourceEvaluates file true env value type q) :
    a.result inputs v = some q := by
  rcases pathOf_result held known ev with ⟨key, rfl, fits⟩ | result
  · cases key <;> simp [Operand.arg] at arg
    subst arg
    exact congrArg some (number_key fits).symm
  · cases o with
    | item | input => cases arg; exact result
    | is => simp [Operand.result] at result
    | call => simp [Operand.arg] at arg

private theorem pathsOf_results (held : names.Hold file inputs env v) : ∀ {types : List String} {args : List Value} {given : List Arg}
    {rs : List Result}, pathsOf file names types args = some given → SourceEvaluatesArgs file true env args types rs →
    Arg.results inputs v given = some rs
  | [], [], _, _, known, .nil => by cases known; rfl
  | _ :: _, _ :: _, _, _, known, .cons first rest => by
    simp only [pathsOf] at known
    split at known <;> try contradiction
    rename_i here later
    cases known
    obtain ⟨o, path, arg⟩ := Option.bind_eq_some_iff.mp here
    simp [Arg.results, pathOf_arg held path arg first, pathsOf_results held later rest]

private theorem callOf_result (held : names.Hold file inputs env v) {type : String} {value : Value} {o : Operand} {q : Result}
    (known : callOf file names value = some o) (ev : SourceEvaluates file true env value type q) :
    o.result file inputs v = some q := by
  unfold callOf at known
  split at known <;> try contradiction
  rename_i key args call
  split at known <;> try contradiction
  rename_i g found
  obtain ⟨given, paths, rfl⟩ := Option.map_eq_some_iff.mp known
  obtain ⟨rs, evaluated, body⟩ := Relations.call_runs call found ev
  simp [Operand.result, pathsOf_results held paths evaluated, answer_eq held.1 found body, named, Result.project]

theorem sideOf_result (held : names.Hold file inputs env v) {type : String} {value : Value} {o : Operand} {q : Result}
    (known : sideOf file names type value = some o) (ev : SourceEvaluates file true env value type q) :
    (∃ key, o = .is key ∧ keyOf q = some key) ∨ o.result file inputs v = some q := by
  unfold sideOf at known
  split at known
  · rename_i path
    cases known
    exact pathOf_result held path ev
  · exact .inr (callOf_result held known ev)

private theorem sideOf_sound (held : names.Hold file inputs env v) {type : String} {value : Value} {o : Operand} {q : Result}
    (known : sideOf file names type value = some o) (ev : SourceEvaluates file true env value type q) :
    o.key file inputs v = keyOf q := by
  rcases sideOf_result held known ev with ⟨key, rfl, fits⟩ | result
  · simp [Operand.key_is, fits]
  · exact result_key result

private theorem test_signs {op : Op} {signs : Signs} (known : signsOfOp op = some signs) (a b : Result) :
    op.test a b = (match keyOf a, keyOf b with | some x, some y => signs.test x y | _, _ => false) := by
  cases op <;> simp [signsOfOp] at known <;> subst signs <;> cases a <;> cases b <;>
    simp only [Op.test, keyOf, signsOf, Signs.test] <;> (try rfl)
  all_goals
    repeat' split
    all_goals simp_all <;> first | omega | grind

theorem branchFact_sound (held : names.Hold file inputs env v) {op : Op} {type : String} {left right : Value} {truth : Bool}
    {a b : Result} (first : SourceEvaluates file true env left type a) (second : SourceEvaluates file true env right type b)
    (decision : op.test a b = truth) :
    ∀ fact ∈ branchFact file names op type left right truth, fact.Holds file inputs v := by
  intro fact member
  unfold branchFact at member
  split at member
  · rename_i l signs r left' sign right'
    cases List.mem_singleton.mp member
    simp only [Fact.Holds, Atom.value, sideOf_sound held left' first, sideOf_sound held right' second]
    rw [← decision, test_signs sign]
  · cases member

theorem Ways.Hold.both {first second : Ways} (a : first.Hold file inputs v) (b : second.Hold file inputs v) :
    (first.both second).Hold file inputs v := by
  obtain ⟨x, inFirst, holds⟩ := a
  obtain ⟨y, inSecond, more⟩ := b
  exact ⟨x ++ y, List.mem_flatMap.mpr ⟨x, inFirst, List.mem_map.mpr ⟨y, inSecond, rfl⟩⟩,
    fun fact member => (List.mem_append.mp member).elim (holds fact) (more fact)⟩

theorem Ways.refute_sound {ways : Ways} {cond : Cond} (ruled : ways.refute cond = true) (known : ways.Hold file inputs v) :
    cond.value file inputs v = false := by
  obtain ⟨facts, member, holds⟩ := known
  exact Cond.refuted_sound holds (List.all_eq_true.mp ruled facts member)

private theorem Ways.nothing : Ways.Hold [[]] file inputs v := ⟨[], by simp, by simp⟩

theorem branchWays_sound (held : names.Hold file inputs env v) : ∀ fuel {op : Op} {type : String} {left right : Value}
    {truth : Bool} {a b : Result}, SourceEvaluates file true env left type a →
      SourceEvaluates file true env right type b → op.test a b = truth →
      (branchWays file names fuel op type left right truth).Hold file inputs v
  | 0, _, _, _, _, _, _, _, _, _, _ => Ways.nothing
  | fuel + 1, op, type, left, right, truth, a, b, first, second, decision => by
    unfold branchWays
    split
    · contradiction
    · cases first; cases second
      simp only [Op.test] at decision
      rw [if_pos decision]
      exact Ways.nothing
    · cases ‹fuel + 1 = _›
      split
      · rename_i plain
        simp only [Bool.and_eq_true, List.isEmpty_iff] at plain
        cases first with
        | ifValue _ x y body =>
          dsimp only at body
          split at body
          · rename_i taken
            rw [plain.1] at body
            cases body with
            | ret value =>
              obtain ⟨facts, member, holds⟩ := (branchWays_sound held fuel x y taken).both
                (branchWays_sound held fuel value second decision)
              exact ⟨facts, List.mem_append_left _ member, holds⟩
          · rename_i skipped
            rw [plain.2] at body
            cases body with
            | ret value =>
              obtain ⟨facts, member, holds⟩ := (branchWays_sound held fuel x y (Bool.eq_false_iff.mpr skipped)).both
                (branchWays_sound held fuel value second decision)
              exact ⟨facts, List.mem_append_right _ member, holds⟩
      · exact Ways.nothing
    · cases ‹fuel + 1 = _›
      exact ⟨_, by simp, branchFact_sound held first second decision⟩

theorem armFact_sound (held : names.Hold file inputs env v) {subject tag : String} {fields : List (String × Result)}
    (found : env.lookup subject = some (.tag tag fields)) :
    ∀ fact ∈ armFact names subject tag, fact.Holds file inputs v := by
  intro fact member
  unfold armFact at member
  split at member
  · rename_i operand known
    cases List.mem_singleton.mp member
    obtain ⟨q, lookup, result⟩ := heldName held known
    rw [found] at lookup
    cases lookup
    simp [Fact.Holds, Atom.value, result_key result, keyOf, Operand.key_is, signsOf, Signs.test]
  · cases member

/-- A name with an operand is bound, so a match on an unbound one says nothing. -/
theorem armFact_unread (held : names.Hold file inputs env v) {subject tag : String} (missing : env.lookup subject = none) :
    ∀ fact ∈ armFact names subject tag, fact.Holds file inputs v := by
  intro fact member
  unfold armFact at member
  split at member
  · rename_i known
    obtain ⟨_, lookup, _⟩ := heldName held known
    rw [missing] at lookup
    contradiction
  · cases member

theorem Names.Hold.bind (held : names.Hold file inputs env v) {n type : String} {value : Value} {q : Result}
    (ev : SourceEvaluates file true env value type q) :
    (names.bind file n type value).Hold file inputs ((n, q) :: env) v := by
  have old : ∀ name operand, (name, operand) ∈ names.filter (·.1 != n) →
      ∃ p, ((n, q) :: env).lookup name = some p ∧ operand.result file inputs v = some p := by
    intro name operand member
    obtain ⟨member, other⟩ := List.mem_filter.mp member
    obtain ⟨p, lookup, result⟩ := held.2 name operand member
    exact ⟨p, by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr (bne_iff_ne.mp other)] using lookup, result⟩
  refine ⟨held.1, fun name operand member => ?_⟩
  unfold Names.bind at member
  dsimp only at member
  split at member
  · rename_i head parts
    split at member
    · exact old name operand member
    · rename_i untagged
      split at member
      · rename_i base known
        rcases List.mem_cons.mp member with same | member
        · cases same
          obtain ⟨p, lookup, result⟩ := heldName held known
          refine ⟨q, by simp, ?_⟩
          cases ev with
          | tagAlone isTag => simp [isTag] at untagged
          | param _ actual projected _ =>
            rw [lookup] at actual; cases actual
            exact (follow_result parts result).trans projected
          | value _ missing _ _ _ _ => rw [lookup] at missing; contradiction
        · exact old name operand member
      · exact old name operand member
  · split at member
    · rename_i known
      rcases List.mem_cons.mp member with same | member
      · cases same
        exact ⟨q, by simp, callOf_result held known ev⟩
      · exact old name operand member
    · exact old name operand member

/-- Whether a call in the body is given what the call in the guarantee is. -/
def sameArguments (file : File) (names : Names) : List Operand → List String → List Value → Bool
  | [], [], [] => true
  | o :: os, type :: types, arg :: args =>
    decide (sideOf file names type arg = some o) &&
      (match o with | .is (.int _) => true | .is _ => false | _ => true) && sameArguments file names os types args
  | _, _, _ => false

theorem sameArguments_sound (held : names.Hold file inputs env v) : ∀ {os : List Operand} {types : List String}
    {args : List Value} {rs : List Result}, SourceEvaluatesArgs file true env args types rs →
    sameArguments file names os types args = true → AllGive file inputs v os rs
  | [], [], [], _, .nil, _ => trivial
  | _ :: _, _ :: _, _ :: _, _, .cons first rest, same => by
    simp only [sameArguments, Bool.and_eq_true, decide_eq_true_eq] at same
    refine ⟨?_, sameArguments_sound held rest same.2⟩
    rcases sideOf_result held same.1.1 first with ⟨key, rfl, fits⟩ | result
    · cases key <;> simp at same
      exact number_key fits
    · split at same
      · simp [Operand.result] at result
      · simp at same
      · rename_i o _ _ _
        cases o <;> simp_all [Operand.Gives]
  | [], _ :: _, _, _, _, same | [], [], _ :: _, _, _, same | _ :: _, [], _, _, _, same
  | _ :: _, _ :: _, [], _, _, same => by simp [sameArguments] at same

/-! ## The condition of a function that is called -/

private def provesDirect (known a : Atom) : Bool :=
  known.left == a.left &&
    ((known.right == a.right && within known.signs a.signs) ||
      match known.right, a.right with
      | .is c, .is d => onlyEqual known.signs && a.signs.test c d
      | _, _ => false)

/-- Whether a known comparison that holds means another does, whichever way each is written. -/
private def Fact.proves (fact : Fact) (a : Atom) : Bool :=
  fact.truth && (provesDirect fact.atom a || provesDirect fact.atom.swap a ||
    provesDirect fact.atom a.swap || provesDirect fact.atom.swap a.swap)

private theorem provesDirect_sound {known a : Atom} (ruled : provesDirect known a = true)
    (holds : known.value file inputs v = true) : a.value file inputs v = true := by
  obtain ⟨l, s, r⟩ := known
  obtain ⟨l', t, r'⟩ := a
  simp only [provesDirect, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at ruled
  obtain ⟨rfl, ruled⟩ := ruled
  simp only [Atom.value] at holds ⊢
  cases left : l.key file inputs v with
  | none => simp [left] at holds
  | some x =>
    cases right : r.key file inputs v with
    | none => simp [left, right] at holds
    | some y =>
      simp only [left, right] at holds
      rcases ruled with ⟨rfl, ruled⟩ | ruled
      · simpa [right] using within_sound ruled holds
      · split at ruled <;> try contradiction
        simp only [Operand.key_is, Option.some.injEq] at right
        subst right
        simp only [Bool.and_eq_true] at ruled
        cases onlyEqual_test ruled.1 holds
        simpa [Operand.key_is] using ruled.2

private theorem Fact.proves_sound {fact : Fact} {a : Atom} (ruled : fact.proves a = true) (known : fact.Holds file inputs v) :
    a.value file inputs v = true := by
  simp only [Fact.proves, Bool.and_eq_true, Bool.or_eq_true] at ruled
  obtain ⟨positive, ruled⟩ := ruled
  have holds := known.trans positive
  have flipped := (Atom.value_swap file inputs v fact.atom).trans holds
  rcases ruled with ((ruled | ruled) | ruled) | ruled
  · exact provesDirect_sound ruled holds
  · exact provesDirect_sound ruled flipped
  · exact (Atom.value_swap file inputs v a).symm.trans (provesDirect_sound ruled holds)
  · exact (Atom.value_swap file inputs v a).symm.trans (provesDirect_sound ruled flipped)

/-- Each way a condition can hold. -/
private def Cond.ways : Cond → Ways
  | .always => [[]]
  | .atom a => [[⟨a, true⟩]]
  | .both a b => a.ways.both b.ways
  | .either a b => a.ways ++ b.ways

private theorem Cond.ways_sound : ∀ {c : Cond}, c.value file inputs v = true → c.ways.Hold file inputs v
  | .always, _ => Ways.nothing
  | .atom _, holds => ⟨_, List.mem_singleton_self _, by
      intro fact member
      cases List.mem_singleton.mp member
      exact holds⟩
  | .both _ _, holds => by
    simp only [Cond.value, Bool.and_eq_true] at holds
    exact (Cond.ways_sound holds.1).both (Cond.ways_sound holds.2)
  | .either _ _, holds => by
    simp only [Cond.value, Bool.or_eq_true] at holds
    rcases holds with holds | holds
    · obtain ⟨facts, member, all⟩ := Cond.ways_sound holds
      exact ⟨facts, List.mem_append_left _ member, all⟩
    · obtain ⟨facts, member, all⟩ := Cond.ways_sound holds
      exact ⟨facts, List.mem_append_right _ member, all⟩

/-- A side of a called function's condition, as its caller sees it: a parameter is the
argument given for it. -/
private def passedInput (file : File) (names : Names) (params : List ParamDecl) (types : List String) (args : List Value)
    (name : String) (parts : List String) : Option Operand :=
  match Relations.argumentFor name params types args with
  | none => none
  | some (value, type) =>
    match sideOf file names type value with
    | none => none
    | some (.is key) => if parts.isEmpty then some (.is key) else none
    | some o => some (o.follow (named parts))

private def passedArg (file : File) (names : Names) (params : List ParamDecl) (types : List String) (args : List Value) :
    Arg → Option Arg
  | .item parts => some (.item parts)
  | .number n => some (.number n)
  | .input name parts => (passedInput file names params types args name parts).bind Operand.arg

private def passedArgs (file : File) (names : Names) (params : List ParamDecl) (types : List String) (args : List Value) :
    List Arg → Option (List Arg)
  | [] => some []
  | a :: as =>
    match passedArg file names params types args a, passedArgs file names params types args as with
    | some b, some more => some (b :: more)
    | _, _ => none

private def passed (file : File) (names : Names) (params : List ParamDecl) (types : List String) (args : List Value) :
    Operand → Option Operand
  | .item parts => some (.item parts)
  | .is key => some (.is key)
  | .input name parts => passedInput file names params types args name parts
  | .call fn given parts => (passedArgs file names params types args given).map (.call fn · parts)

/-- Whether an operand is one a call in a guarantee can be given. -/
private def Operand.whole : Operand → Bool
  | .is (.int _) => true
  | .is _ => false
  | _ => true

/-- Whether a call that a called function's guarantee compares with is, for its caller, a call
given `want`. -/
def passedArguments (file : File) (names : Names) (params : List ParamDecl) (types : List String) (args : List Value) :
    List Operand → List Operand → Bool
  | [], [] => true
  | o :: os, w :: ws => decide (passed file names params types args o = some w) &&
      w.whole && passedArguments file names params types args os ws
  | _, _ => false

/-- Whether known comparisons mean a called function's condition holds. -/
private def Cond.shown (known : List Fact) (outer : Operand → Option Operand) : Cond → Bool
  | .always => true
  | .atom a =>
    match outer a.left, outer a.right with
    | some l, some r => known.any (·.proves ⟨l, a.signs, r⟩) ||
        match l, r with
        | .is c, .is d => a.signs.test c d
        | _, _ => false
    | _, _ => false
  | .both a b => a.shown known outer && b.shown known outer
  | .either a b => a.shown known outer || b.shown known outer

/-- Whether every item a condition is about is one a called function's condition is about, where
`known` is what the branches around the call say. -/
def Cond.within (cond inner : Cond) (known : Ways) (file : File) (names : Names) (params : List ParamDecl) (types : List String)
    (args : List Value) : Bool :=
  (cond.ways.both known).all fun known => inner.shown known (passed file names params types args)

private theorem passedArg_sound (held : names.Hold file inputs env v) {params : List ParamDecl} {types : List String}
    {args : List Value} {values : List Result} (evaluated : SourceEvaluatesArgs file true env args types values)
    {a b : Arg} (known : passedArg file names params types args a = some b) :
    a.result (bindParams params values) v = b.result inputs v := by
  cases a with
  | item | number => cases known; rfl
  | input name parts =>
    obtain ⟨o, known, arg⟩ := Option.bind_eq_some_iff.mp known
    unfold passedInput at known
    split at known <;> try contradiction
    rename_i value type found
    obtain ⟨q, lookup, ev⟩ := Relations.argumentFor_sound evaluated found
    split at known <;> try contradiction
    · rename_i key side
      split at known <;> try contradiction
      rename_i whole
      cases known
      cases key <;> simp [Operand.arg] at arg
      subst arg
      rcases sideOf_result held side ev with ⟨_, same, fits⟩ | result
      · cases same
        simp [Arg.result, lookup, List.isEmpty_iff.mp whole, named, Result.project, number_key fits]
      · simp [Operand.result] at result
    · rename_i o' written side
      cases known
      rcases sideOf_result held side ev with ⟨key, same, _⟩ | result
      · exact absurd same (written key)
      · have there := follow_result (named parts) result
        cases o' with
        | is key => exact absurd rfl (written key)
        | call => simp [Operand.follow, Operand.arg] at arg
        | item | input =>
          simp only [Operand.follow, Operand.arg, Option.some.injEq] at arg
          subst arg
          exact (by simp [Arg.result, lookup] : _ = q.project (named parts)).trans there.symm

private theorem passedArgs_sound (held : names.Hold file inputs env v) {params : List ParamDecl} {types : List String}
    {args : List Value} {values : List Result} (evaluated : SourceEvaluatesArgs file true env args types values) :
    ∀ {as bs : List Arg}, passedArgs file names params types args as = some bs →
      Arg.results (bindParams params values) v as = Arg.results inputs v bs
  | [], _, known => by cases known; rfl
  | _ :: _, _, known => by
    simp only [passedArgs] at known
    split at known <;> try contradiction
    rename_i first later
    cases known
    simp [Arg.results, passedArg_sound held evaluated first, passedArgs_sound held evaluated later]

private theorem passed_sound (held : names.Hold file inputs env v) {params : List ParamDecl} {types : List String}
    {args : List Value} {values : List Result} (evaluated : SourceEvaluatesArgs file true env args types values)
    {o seen : Operand} (known : passed file names params types args o = some seen) :
    o.key file (bindParams params values) v = seen.key file inputs v := by
  cases o with
  | item => cases known; rfl
  | is => cases known; rfl
  | call =>
    obtain ⟨given, same, rfl⟩ := Option.map_eq_some_iff.mp known
    simp [Operand.key, Operand.result, passedArgs_sound held evaluated same]
  | input name parts =>
    simp only [passed, passedInput] at known
    split at known <;> try contradiction
    rename_i value type found
    obtain ⟨a, lookup, ev⟩ := Relations.argumentFor_sound evaluated found
    split at known <;> try contradiction
    · rename_i key side
      split at known <;> try contradiction
      rename_i whole
      cases known
      rcases sideOf_result held side ev with ⟨_, same, fits⟩ | result
      · cases same
        simp [Operand.key, Operand.result, lookup, List.isEmpty_iff.mp whole, named, Result.project, fits]
      · simp [Operand.result] at result
    · rename_i o' written side
      cases known
      rcases sideOf_result held side ev with ⟨key, same, _⟩ | result
      · exact absurd same (written key)
      · have there := follow_result (named parts) result
        have here : (Operand.input name parts).result file (bindParams params values) v = a.project (named parts) := by
          simp [Operand.result, lookup]
        cases projected : a.project (named parts) with
        | none =>
          rw [projected] at there here
          have silent : ∀ {o : Operand} {env}, (∀ key, o ≠ .is key) → o.result file env v = none → o.key file env v = none := by
            intro o env plain none
            cases o <;> simp_all [Operand.key]
          rw [silent (by simp) here, silent ?_ there]
          intro key same
          cases o' <;> simp [Operand.follow] at same
          exact written _ rfl
        | some q =>
          rw [projected] at there here
          rw [result_key here, result_key there]

private theorem passed_gives (held : names.Hold file inputs env v) {params : List ParamDecl} {types : List String}
    {args : List Value} {values : List Result} (evaluated : SourceEvaluatesArgs file true env args types values)
    {o w : Operand} {q : Result} (known : passed file names params types args o = some w)
    (whole : w.whole = true)
    (gives : o.Gives file (bindParams params values) v q) : w.Gives file inputs v q := by
  cases o with
  | item => cases known; exact gives
  | is key => cases known; cases key <;> exact gives
  | call =>
    obtain ⟨given, same, rfl⟩ := Option.map_eq_some_iff.mp known
    simpa [Operand.Gives, Operand.result, passedArgs_sound held evaluated same] using gives
  | input name parts =>
    simp only [passed, passedInput] at known
    split at known <;> try contradiction
    rename_i value type found
    obtain ⟨a, lookup, ev⟩ := Relations.argumentFor_sound evaluated found
    simp only [Operand.Gives, Operand.result, lookup, Option.bind_some] at gives
    split at known <;> try contradiction
    · rename_i key side
      split at known <;> try contradiction
      rename_i empty
      cases known
      cases List.isEmpty_iff.mp empty
      simp only [named, List.map_nil, Result.project, Option.some.injEq] at gives
      subst gives
      rcases sideOf_result held side ev with ⟨_, same, fits⟩ | result
      · cases same
        cases key <;> simp [Operand.whole] at whole
        exact number_key fits
      · simp [Operand.result] at result
    · rename_i o' written side
      cases known
      rcases sideOf_result held side ev with ⟨key, same, _⟩ | result
      · exact absurd same (written key)
      · have there := (follow_result (named parts) result).trans gives
        cases o' with
        | is key => exact absurd rfl (written key)
        | item | input | call => exact there

theorem passedArguments_gives (held : names.Hold file inputs env v) {params : List ParamDecl} {types : List String}
    {args : List Value} {values : List Result} (evaluated : SourceEvaluatesArgs file true env args types values) :
    ∀ {os ws : List Operand} {rs : List Result}, passedArguments file names params types args os ws = true →
      AllGive file (bindParams params values) v os rs → AllGive file inputs v ws rs
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, gives => by simp [AllGive] at gives
  | _ :: _, _ :: _, [], _, gives => by simp [AllGive] at gives
  | _ :: _, _ :: _, _ :: _, same, gives => by
    simp only [passedArguments, Bool.and_eq_true, decide_eq_true_eq] at same
    exact ⟨passed_gives held evaluated same.1.1 same.1.2 gives.1, passedArguments_gives held evaluated same.2 gives.2⟩
  | [], _ :: _, _, same, _ | _ :: _, [], _, same, _ => by simp [passedArguments] at same

private theorem Cond.shown_sound {outer : Operand → Option Operand} {other : Env} {known : List Fact}
    (same : ∀ {o seen}, outer o = some seen → o.key file other v = seen.key file inputs v)
    (facts : ∀ fact ∈ known, fact.Holds file inputs v) :
    ∀ {c : Cond}, c.shown known outer = true → c.value file other v = true
  | .always, _ => rfl
  | .atom a, shown => by
    simp only [Cond.shown] at shown
    split at shown <;> try contradiction
    rename_i l r left right
    have eq : a.value file other v = (Atom.mk l a.signs r).value file inputs v := by simp only [Atom.value, same left, same right]
    simp only [Cond.value, eq]
    simp only [Bool.or_eq_true] at shown
    rcases shown with shown | shown
    · obtain ⟨fact, member, proved⟩ := List.any_eq_true.mp shown
      exact fact.proves_sound proved (facts fact member)
    · split at shown <;> try contradiction
      simpa [Atom.value, Operand.key_is] using shown
  | .both _ _, shown => by
    simp only [Cond.shown, Bool.and_eq_true] at shown
    simp [Cond.value, Cond.shown_sound same facts shown.1, Cond.shown_sound same facts shown.2]
  | .either _ _, shown => by
    simp only [Cond.shown, Bool.or_eq_true] at shown
    rcases shown with shown | shown <;> simp [Cond.value, Cond.shown_sound same facts shown]

theorem Cond.within_sound {cond inner : Cond} (held : names.Hold file inputs env v) {params : List ParamDecl}
    {types : List String} {args : List Value} {values : List Result}
    (evaluated : SourceEvaluatesArgs file true env args types values)
    {known : Ways} (said : known.Hold file inputs v)
    (ruled : cond.within inner known file names params types args = true) (holds : cond.value file inputs v = true) :
    inner.value file (bindParams params values) v = true := by
  obtain ⟨facts, member, all⟩ := (Cond.ways_sound holds).both said
  exact Cond.shown_sound (passed_sound held evaluated) all (List.all_eq_true.mp ruled facts member)

end Buttermilk.Verification.EachCondition
