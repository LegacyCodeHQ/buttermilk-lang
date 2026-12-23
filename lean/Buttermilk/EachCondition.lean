import Buttermilk.ClaimValue
import Buttermilk.GuardedIdentity

/-!
# Which items a guarantee is about

`for row in rows when row.status == open and row.launch == launch.id` (notebook:
reference/verification, A guarantee for some items). A turn of a fold may skip an
item only when what its branches say rules the condition out. This module turns the
condition into comparisons of parts of the item and of the inputs, and proves when
known comparisons refute it.
-/

namespace Buttermilk.Verification.EachCondition

/-- What a comparison sees of a value. A choice is compared by its tag. -/
inductive Key where
  | int (n : Int)
  | text (s : String)
  | tag (name : String)
  deriving DecidableEq

def keyOf : Result → Option Key
  | .number n => some (.int n)
  | .text s => some (.text s)
  | .tag name _ => some (.tag name)
  | _ => none

/-- A side of a comparison: a part of the item, a part of an input, or a fixed value. -/
inductive Operand where
  | item (parts : List String)
  | input (name : String) (parts : List String)
  | is (key : Key)
  deriving DecidableEq

def named (parts : List String) : List Name := parts.map fun s => ⟨s, ⟨0, 0⟩⟩

/-- What an operand's path leads to, for an item and the function's inputs. -/
def Operand.result (inputs : Env) (item : Result) : Operand → Option Result
  | .item parts => item.project (named parts)
  | .input name parts => (inputs.lookup name).bind (·.project (named parts))
  | .is _ => none

def Operand.key (inputs : Env) (item : Result) : Operand → Option Key
  | .is key => some key
  | operand => (operand.result inputs item).bind keyOf

theorem Operand.key_is {inputs : Env} {item : Result} (key : Key) : (Operand.is key).key inputs item = some key := rfl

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
  | _, _ => false

theorem Signs.test_swap (s : Signs) (a b : Key) : s.swap.test b a = s.test a b := by
  obtain ⟨lt, eq, gt⟩ := s
  cases a <;> cases b <;> simp only [Signs.test, Signs.swap]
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

/-- Two operands and the orders asked of them. -/
structure Atom where
  left : Operand
  signs : Signs
  right : Operand
  deriving DecidableEq

def Atom.swap (a : Atom) : Atom := ⟨a.right, a.signs.swap, a.left⟩

def Atom.value (inputs : Env) (item : Result) (a : Atom) : Bool :=
  match a.left.key inputs item, a.right.key inputs item with
  | some l, some r => a.signs.test l r
  | _, _ => false

theorem Atom.value_swap (inputs : Env) (item : Result) (a : Atom) : a.swap.value inputs item = a.value inputs item := by
  simp only [Atom.value, Atom.swap]
  cases a.left.key inputs item <;> cases a.right.key inputs item <;> simp [Signs.test_swap]

/-- A comparison a branch was taken on, and how it came out. -/
structure Fact where
  atom : Atom
  truth : Bool

def Fact.Holds (inputs : Env) (item : Result) (fact : Fact) : Prop := fact.atom.value inputs item = fact.truth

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

private theorem refutesDirect_sound {inputs : Env} {item : Result} {known a : Atom} {truth : Bool}
    (ruled : refutesDirect known truth a = true) (fact : known.value inputs item = truth)
    (holds : a.value inputs item = true) : False := by
  obtain ⟨l, s, r⟩ := known
  obtain ⟨l', t, r'⟩ := a
  simp only [refutesDirect, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at ruled
  obtain ⟨rfl, ruled⟩ := ruled
  simp only [Atom.value] at fact holds
  cases left : l.key inputs item with
  | none => simp [left] at holds
  | some x =>
    cases right : r'.key inputs item with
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

theorem Fact.refutes_sound {inputs : Env} {item : Result} {fact : Fact} {a : Atom} (ruled : fact.refutes a = true)
    (known : fact.Holds inputs item) : a.value inputs item = false := by
  cases holds : a.value inputs item with
  | false => rfl
  | true =>
    exfalso
    have flipped := (Atom.value_swap inputs item fact.atom).trans known
    have other := (Atom.value_swap inputs item a).trans holds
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

def Cond.value (inputs : Env) (item : Result) : Cond → Bool
  | .always => true
  | .atom a => a.value inputs item
  | .both a b => a.value inputs item && b.value inputs item
  | .either a b => a.value inputs item || b.value inputs item

/-- Whether known comparisons rule the condition out: one side of an `and`, both of an `or`. -/
def Cond.refuted (known : List Fact) : Cond → Bool
  | .always => false
  | .atom a => known.any (·.refutes a)
  | .both a b => a.refuted known || b.refuted known
  | .either a b => a.refuted known && b.refuted known

theorem Cond.refuted_sound {inputs : Env} {item : Result} {known : List Fact}
    (facts : ∀ fact ∈ known, fact.Holds inputs item) :
    ∀ {c : Cond}, c.refuted known = true → c.value inputs item = false
  | .always, ruled => by simp [Cond.refuted] at ruled
  | .atom a, ruled => by
    obtain ⟨fact, member, ruled⟩ := List.any_eq_true.mp ruled
    exact fact.refutes_sound ruled (facts fact member)
  | .both a b, ruled => by
    simp only [Cond.refuted, Bool.or_eq_true] at ruled
    rcases ruled with ruled | ruled <;> simp [Cond.value, Cond.refuted_sound facts ruled]
  | .either a b, ruled => by
    simp only [Cond.refuted, Bool.and_eq_true] at ruled
    simp [Cond.value, Cond.refuted_sound facts ruled.1, Cond.refuted_sound facts ruled.2]

private def Operand.inputs : Operand → List String
  | .input name _ => [name]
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
    | _ => true

/-! ## Reading a condition -/

def Operand.follow (parts : List Name) : Operand → Operand
  | .item before => .item (before ++ parts.map Name.text)
  | .input name before => .input name (before ++ parts.map Name.text)
  | .is key => .is key

private theorem named_text {r : Result} (parts : List Name) : r.project (named (parts.map Name.text)) = r.project parts :=
  projectNames (by simp [named, Function.comp_def])

private theorem named_append (a b : List String) : named (a ++ b) = named a ++ named b := by simp [named]

private theorem project_append {r a : Result} {parts : List Name} (tail : List Name)
    (h : r.project parts = some a) : r.project (parts ++ tail) = a.project tail := by
  induction parts generalizing r with
  | nil => simp [Result.project] at h; subst r; rfl
  | cons p ps ih =>
    cases r <;> simp only [List.cons_append, Result.project] at h ⊢ <;> try contradiction
    all_goals
      repeat' split at h <;> simp_all only [↓reduceIte] <;> try contradiction
      all_goals first | rfl | apply ih; assumption

private theorem follow_result {inputs : Env} {v : Result} {o : Operand} {q : Result} (parts : List Name) (known : o.result inputs v = some q) :
    (o.follow parts).result inputs v = q.project parts := by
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

/-- A tag of a type that has no parts, and that nothing is named. -/
private def tagOf (file : File) (f : FnDecl) (item type : String) : Value → Option Operand
  | .path tag [] =>
    if tag.text != item && tag.text != "result" && !f.params.any (·.name.text == tag.text) &&
        (choiceOf? file type tag.text).any (·.parts.isEmpty) then some (.is (.tag tag.text))
    else none
  | _ => none

private def atomOf (file : File) (f : FnDecl) (item itemType : String) (l : Value) (c : Comparison) (r : Value) : Option Atom :=
  match operandOf file f item itemType l, operandOf file f item itemType r with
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
  match operandOf file f item itemType l, r with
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
  | number named body _ | text named body _ | parts named body _ | list named body _ _ =>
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

private theorem operandOf_sound {env : Env} (reads : Reads f item args v env) (listOK : ListOK file) (shapes : ShapeArgs file args f.params)
    (shape : HasShape file v itemType) {value : Value} {o : Operand} {sort : Sort'}
    (known : operandOf file f item itemType value = some (o, sort)) :
    ∃ q, claimValue file env value = some (.ofResult q) ∧
      o.key (bindParams f.params args) v = keyOf q ∧ Fits file sort q ∧
        ((∃ key, o = .is key ∧ ∀ type, sort ≠ .choice type) ∨ o.result (bindParams f.params args) v = some q) := by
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

private theorem compare_text (c : Comparison) (only : (decide (c = .eq) || decide (c = .ne)) = true) (a b : String) :
    compareClaim c (.other (.text a)) (.other (.text b)) = some ((signsOf c).test (.text a) (.text b)) := by
  cases c <;> simp at only <;> by_cases h : a = b <;> simp [compareClaim, signsOf, Signs.test, h]

private theorem compare_int (c : Comparison) (a b : Int) :
    compareClaim c (.int a) (.int b) = some ((signsOf c).test (.int a) (.int b)) := by
  cases c <;> simp only [compareClaim, signsOf, Signs.test, Option.some.injEq] <;> repeat' split
  all_goals simp <;> omega

private theorem atomOf_sound {env : Env} (reads : Reads f item args v env) (listOK : ListOK file) (shapes : ShapeArgs file args f.params)
    (shape : HasShape file v itemType) {left right : Value} {c : Comparison} {a : Atom}
    (known : atomOf file f item itemType left c right = some a) :
    conditionValue file env (.compare left c right) = some (a.value (bindParams f.params args) v) := by
  unfold atomOf at known
  split at known
  · rename_i first second
    cases known
    obtain ⟨p, leftValue, leftKey, ⟨x, rfl⟩, _⟩ := operandOf_sound reads listOK shapes shape first
    obtain ⟨q, rightValue, rightKey, ⟨y, rfl⟩, _⟩ := operandOf_sound reads listOK shapes shape second
    simp [conditionValue, leftValue, rightValue, Atom.value, leftKey, rightKey, keyOf, ClaimValue.ofResult, compare_int]
  · rename_i first second
    split at known <;> try contradiction
    rename_i only
    cases known
    obtain ⟨p, leftValue, leftKey, ⟨x, rfl⟩, _⟩ := operandOf_sound reads listOK shapes shape first
    obtain ⟨q, rightValue, rightKey, ⟨y, rfl⟩, _⟩ := operandOf_sound reads listOK shapes shape second
    simp [conditionValue, leftValue, rightValue, Atom.value, leftKey, rightKey, keyOf, ClaimValue.ofResult, compare_text _ only]
  · rename_i first _
    split at known <;> try contradiction
    rename_i only
    obtain ⟨b, second, rfl⟩ := Option.map_eq_some_iff.mp known
    obtain ⟨p, leftValue, leftKey, ⟨tag, fields, rfl, tagShape⟩, _⟩ := operandOf_sound reads listOK shapes shape first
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
    obtain ⟨p, rightValue, rightKey, ⟨tag, fields, rfl, tagShape⟩, _⟩ := operandOf_sound reads listOK shapes shape second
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
      ∀ q, (o.follow [p.name]).result (bindParams f.params args) v = some q → HasShape file q p.type.text →
        (c = .eq → a.value (bindParams f.params args) v = decide (q = b.toResult)) ∧
        (c = .ne → a.value (bindParams f.params args) v = !decide (q = b.toResult)) := by
  have keyed : ∀ {o : Operand} {q}, o.result (bindParams f.params args) v = some q →
      o.key (bindParams f.params args) v = keyOf q := by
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
      ∃ rs, claimFields file env written = some rs ∧
        ∀ fields, ShapeParts file fields ps →
          (∀ p ∈ ps, (o.follow [p.name]).result (bindParams f.params args) v = fields.lookup p.name.text) →
          (c = .eq → atoms.all (·.value (bindParams f.params args) v) = decide (fields = rs)) ∧
          (c = .ne → atoms.any (·.value (bindParams f.params args) v) = !decide (fields = rs))
  | [], [], _, known => by
    cases known
    refine ⟨[], by simp [claimFields], fun fields parts _ => ?_⟩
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
    obtain ⟨rs, values, others⟩ := partAtoms_value reads listOK shapes shape later
    refine ⟨(name.text, b.toResult) :: rs, by simp [claimFields, value, values], fun fields parts reads => ?_⟩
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

private theorem allOf (inputs : Env) (item : Result) (last : Cond) : ∀ atoms : List Atom,
    (atoms.foldr (fun a rest => Cond.both (.atom a) rest) last).value inputs item =
      (atoms.all (·.value inputs item) && last.value inputs item)
  | [] => by simp
  | a :: rest => by simp [Cond.value, allOf inputs item last rest, Bool.and_assoc]

private theorem anyOf (inputs : Env) (item : Result) (last : Cond) : ∀ atoms : List Atom,
    (atoms.foldr (fun a rest => Cond.either (.atom a) rest) last).value inputs item =
      (atoms.any (·.value inputs item) || last.value inputs item)
  | [] => by simp
  | a :: rest => by simp [Cond.value, anyOf inputs item last rest, Bool.or_assoc]

private theorem taggedOf_sound {env : Env} (reads : Reads f item args v env) (listOK : ListOK file) (shapes : ShapeArgs file args f.params)
    (shape : HasShape file v itemType) {left right : Value} {c : Comparison} {cond : Cond}
    (known : taggedOf file f item itemType left c right = some cond) :
    conditionValue file env (.compare left c right) =
        some (cond.value (bindParams f.params args) v) ∧
      conditionValue file env (.compare right c left) =
        some (cond.value (bindParams f.params args) v) := by
  unfold taggedOf at known
  split at known <;> try contradiction
  rename_i o type name written side
  split at known <;> try contradiction
  rename_i choice found
  split at known <;> try contradiction
  rename_i atoms parts
  obtain ⟨q, leftValue, key, ⟨tag, fields, rfl, tagShape⟩, result⟩ := operandOf_sound reads listOK shapes shape side
  have result : o.result (bindParams f.params args) v = some (.tag tag fields) := by
    rcases result with ⟨_, _, other⟩ | result
    · exact absurd rfl (other type)
    · exact result
  obtain ⟨rs, values, compared⟩ := partAtoms_value reads listOK shapes shape parts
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
    split at known <;> try contradiction
    · cases known
      rw [allOf, truth.1 rfl]
      by_cases eq : fields = rs <;>
        simp [conditionValue, leftValue, rightValue, ClaimValue.ofResult, compareClaim, eq, eq_comm (a := rs),
          Cond.value, Atom.value, key, keyOf, Operand.key_is, signsOf, Signs.test]
    · cases known
      rw [anyOf, truth.2 rfl]
      by_cases eq : fields = rs <;>
        simp [conditionValue, leftValue, rightValue, ClaimValue.ofResult, compareClaim, eq, eq_comm (a := rs),
          Cond.value, Atom.value, key, keyOf, Operand.key_is, signsOf, Signs.test]
  · split at known <;> try contradiction
    all_goals
      cases known
      simp [conditionValue, leftValue, rightValue, ClaimValue.ofResult, compareClaim, allOf, anyOf, same, Ne.symm same,
        Cond.value, Atom.value, key, keyOf, Operand.key_is, signsOf, Signs.test]

/-- A condition read here always has an answer, and it is the one the claim gives. -/
theorem condOf_sound {env : Env} (reads : Reads f item args v env) (listOK : ListOK file) (shapes : ShapeArgs file args f.params) (shape : HasShape file v itemType) :
    ∀ {condition : Condition} {c : Cond}, condOf file f item itemType condition = some c →
      conditionValue file env condition =
        some (c.value (bindParams f.params args) v)
  | .compare _ _ _, _, known => by
    simp only [condOf] at known
    split at known
    · rename_i read
      cases known
      exact atomOf_sound reads listOK shapes shape read
    · split at known
      · rename_i read
        cases known
        exact (taggedOf_sound reads listOK shapes shape read).1
      · exact (taggedOf_sound reads listOK shapes shape known).2
  | .both a b, _, known => by
    simp only [condOf, Option.bind_eq_bind, Option.pure_def] at known
    obtain ⟨x, first, known⟩ := Option.bind_eq_some_iff.mp known
    obtain ⟨y, second, known⟩ := Option.bind_eq_some_iff.mp known
    cases known
    simp [conditionValue, condOf_sound reads listOK shapes shape first, condOf_sound reads listOK shapes shape second, Cond.value]
  | .either a b, _, known => by
    simp only [condOf, Option.bind_eq_bind, Option.pure_def] at known
    obtain ⟨x, first, known⟩ := Option.bind_eq_some_iff.mp known
    obtain ⟨y, second, known⟩ := Option.bind_eq_some_iff.mp known
    cases known
    simp [conditionValue, condOf_sound reads listOK shapes shape first, condOf_sound reads listOK shapes shape second, Cond.value]

/-! ## What a branch says -/

/-- The names a turn can read, each with the part of the item or of an input it holds. -/
abbrev Names := List (String × Operand)

/-- Each name holds what its operand leads to. -/
def Names.Hold (names : Names) (inputs env : Env) (item : Result) : Prop :=
  ∀ name operand, (name, operand) ∈ names → ∃ q, env.lookup name = some q ∧ operand.result inputs item = some q

/-- A side of a branch's comparison, written where `type` is expected. -/
def sideOf (file : File) (names : Names) (type : String) : Value → Option Operand
  | .number text _ => some (.is (.int text.toInt!))
  | .text text _ => some (.is (.text text))
  | .path head parts =>
    if parts.isEmpty && (choiceOf? file type head.text).isSome then some (.is (.tag head.text))
    else (names.find? (·.1 == head.text)).map fun known => known.2.follow parts
  | _ => none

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

/-- What a comparison that came out as `truth` says. -/
def branchFact (file : File) (names : Names) (op : Op) (type : String) (left right : Value) (truth : Bool) : List Fact :=
  match sideOf file names type left, signsOfOp op, sideOf file names type right with
  | some l, some signs, some r => [⟨⟨l, signs, r⟩, truth⟩]
  | _, _, _ => []

/-- What is known where one of several ways led: the facts of each way. -/
abbrev Ways := List (List Fact)

def Ways.Hold (ways : Ways) (inputs : Env) (item : Result) : Prop :=
  ∃ facts ∈ ways, ∀ fact ∈ facts, fact.Holds inputs item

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
  | _ => rest

variable {inputs env : Env} {names : Names}

private theorem result_key {o : Operand} {q : Result} (known : o.result inputs v = some q) : o.key inputs v = keyOf q := by
  cases o <;> simp_all [Operand.key, Operand.result]

private theorem heldName (held : names.Hold inputs env v) {name : String} {found : String × Operand}
    (known : names.find? (·.1 == name) = some found) : ∃ q, env.lookup name = some q ∧ found.2.result inputs v = some q := by
  have same : found.1 = name := by simpa using List.find?_some known
  exact same ▸ held found.1 found.2 (List.mem_of_find?_eq_some known)

private theorem sideOf_result (held : names.Hold inputs env v) {type : String} {value : Value} {o : Operand} {q : Result}
    (known : sideOf file names type value = some o) (ev : SourceEvaluates file true env value type q) :
    (∃ key, o = .is key ∧ keyOf q = some key) ∨ o.result inputs v = some q := by
  unfold sideOf at known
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

private theorem sideOf_sound (held : names.Hold inputs env v) {type : String} {value : Value} {o : Operand} {q : Result}
    (known : sideOf file names type value = some o) (ev : SourceEvaluates file true env value type q) :
    o.key inputs v = keyOf q := by
  rcases sideOf_result held known ev with ⟨key, rfl, fits⟩ | result
  · simp [Operand.key_is, fits]
  · exact result_key result

private theorem test_signs {op : Op} {signs : Signs} (known : signsOfOp op = some signs) (a b : Result) :
    op.test a b = (match keyOf a, keyOf b with | some x, some y => signs.test x y | _, _ => false) := by
  cases op <;> simp [signsOfOp] at known <;> subst signs <;> cases a <;> cases b <;>
    simp only [Op.test, keyOf, signsOf, Signs.test] <;> (try rfl)
  all_goals
    repeat' split
    all_goals simp_all <;> omega

theorem branchFact_sound (held : names.Hold inputs env v) {op : Op} {type : String} {left right : Value} {truth : Bool}
    {a b : Result} (first : SourceEvaluates file true env left type a) (second : SourceEvaluates file true env right type b)
    (decision : op.test a b = truth) :
    ∀ fact ∈ branchFact file names op type left right truth, fact.Holds inputs v := by
  intro fact member
  unfold branchFact at member
  split at member
  · rename_i l signs r left' sign right'
    cases List.mem_singleton.mp member
    simp only [Fact.Holds, Atom.value, sideOf_sound held left' first, sideOf_sound held right' second]
    rw [← decision, test_signs sign]
  · cases member

theorem Ways.Hold.both {first second : Ways} (a : first.Hold inputs v) (b : second.Hold inputs v) :
    (first.both second).Hold inputs v := by
  obtain ⟨x, inFirst, holds⟩ := a
  obtain ⟨y, inSecond, more⟩ := b
  exact ⟨x ++ y, List.mem_flatMap.mpr ⟨x, inFirst, List.mem_map.mpr ⟨y, inSecond, rfl⟩⟩,
    fun fact member => (List.mem_append.mp member).elim (holds fact) (more fact)⟩

theorem Ways.refute_sound {ways : Ways} {cond : Cond} (ruled : ways.refute cond = true) (known : ways.Hold inputs v) :
    cond.value inputs v = false := by
  obtain ⟨facts, member, holds⟩ := known
  exact Cond.refuted_sound holds (List.all_eq_true.mp ruled facts member)

private theorem Ways.nothing : Ways.Hold [[]] inputs v := ⟨[], by simp, by simp⟩

theorem branchWays_sound (held : names.Hold inputs env v) : ∀ fuel {op : Op} {type : String} {left right : Value}
    {truth : Bool} {a b : Result}, SourceEvaluates file true env left type a →
      SourceEvaluates file true env right type b → op.test a b = truth →
      (branchWays file names fuel op type left right truth).Hold inputs v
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

theorem armFact_sound (held : names.Hold inputs env v) {subject tag : String} {fields : List (String × Result)}
    (found : env.lookup subject = some (.tag tag fields)) :
    ∀ fact ∈ armFact names subject tag, fact.Holds inputs v := by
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
theorem armFact_unread (held : names.Hold inputs env v) {subject tag : String} (missing : env.lookup subject = none) :
    ∀ fact ∈ armFact names subject tag, fact.Holds inputs v := by
  intro fact member
  unfold armFact at member
  split at member
  · rename_i known
    obtain ⟨_, lookup, _⟩ := heldName held known
    rw [missing] at lookup
    contradiction
  · cases member

theorem Names.Hold.bind (held : names.Hold inputs env v) {n type : String} {value : Value} {q : Result}
    (ev : SourceEvaluates file true env value type q) :
    (names.bind file n type value).Hold inputs ((n, q) :: env) v := by
  have old : ∀ name operand, (name, operand) ∈ names.filter (·.1 != n) →
      ∃ p, ((n, q) :: env).lookup name = some p ∧ operand.result inputs v = some p := by
    intro name operand member
    obtain ⟨member, other⟩ := List.mem_filter.mp member
    obtain ⟨p, lookup, result⟩ := held name operand member
    exact ⟨p, by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr (bne_iff_ne.mp other)] using lookup, result⟩
  intro name operand member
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
  · exact old name operand member

/-! ## A call that a guarantee compares with -/

/-- What an operand is, whole. A fixed value is a number here. -/
def Operand.Gives (inputs : Env) (item : Result) : Operand → Result → Prop
  | .is (.int n), q => q = .number n
  | .is _, _ => False
  | o, q => o.result inputs item = some q

def AllGive (inputs : Env) (item : Result) : List Operand → List Result → Prop
  | [], [] => True
  | o :: os, q :: qs => o.Gives inputs item q ∧ AllGive inputs item os qs
  | _, _ => False

theorem Operand.Gives.same {o : Operand} {a b : Result} (first : o.Gives inputs v a) (second : o.Gives inputs v b) : a = b := by
  cases o with
  | is key => cases key <;> simp_all [Operand.Gives]
  | item | input => simp only [Operand.Gives] at first second; rw [first] at second; exact Option.some.inj second

theorem AllGive.same : ∀ {os : List Operand} {a b : List Result}, AllGive inputs v os a → AllGive inputs v os b → a = b
  | [], [], [], _, _ => rfl
  | [], _ :: _, _, first, _ | [], _, _ :: _, _, first => by simp [AllGive] at first
  | _ :: _, [], _, first, _ => by simp [AllGive] at first
  | _ :: _, _ :: _, [], _, second => by simp [AllGive] at second
  | _ :: _, _ :: _, _ :: _, first, second => by rw [first.1.same second.1, AllGive.same first.2 second.2]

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

/-- Whether a call in the body is given what the call in the guarantee is. -/
def sameArguments (file : File) (names : Names) : List Operand → List String → List Value → Bool
  | [], [], [] => true
  | o :: os, type :: types, arg :: args =>
    decide (sideOf file names type arg = some o) &&
      (match o with | .is (.int _) => true | .is _ => false | _ => true) && sameArguments file names os types args
  | _, _, _ => false

private theorem number_key {q : Result} {n : Int} (fits : keyOf q = some (.int n)) : q = .number n := by
  cases q <;> simp [keyOf] at fits
  exact congrArg _ fits

theorem sameArguments_sound (held : names.Hold inputs env v) : ∀ {os : List Operand} {types : List String}
    {args : List Value} {rs : List Result}, SourceEvaluatesArgs file true env args types rs →
    sameArguments file names os types args = true → AllGive inputs v os rs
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

/-- The arguments a guarantee writes are what its operands lead to. -/
theorem writtenArguments_sound {file : File} {f : FnDecl} {item : String} {args : List Result} {env : Env}
    (reads : Reads f item args v env) (count : args.length = f.params.length) :
    ∀ {written : List Value} {types : List String} {os : List Operand} {rs : List Result},
      writtenArguments file f item written types = some os →
      SourceEvaluatesArgs file true env written types rs →
      AllGive (bindParams f.params args) v os rs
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
    (holds : known.value inputs v = true) : a.value inputs v = true := by
  obtain ⟨l, s, r⟩ := known
  obtain ⟨l', t, r'⟩ := a
  simp only [provesDirect, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at ruled
  obtain ⟨rfl, ruled⟩ := ruled
  simp only [Atom.value] at holds ⊢
  cases left : l.key inputs v with
  | none => simp [left] at holds
  | some x =>
    cases right : r.key inputs v with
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

private theorem Fact.proves_sound {fact : Fact} {a : Atom} (ruled : fact.proves a = true) (known : fact.Holds inputs v) :
    a.value inputs v = true := by
  simp only [Fact.proves, Bool.and_eq_true, Bool.or_eq_true] at ruled
  obtain ⟨positive, ruled⟩ := ruled
  have holds := known.trans positive
  have flipped := (Atom.value_swap inputs v fact.atom).trans holds
  rcases ruled with ((ruled | ruled) | ruled) | ruled
  · exact provesDirect_sound ruled holds
  · exact provesDirect_sound ruled flipped
  · exact (Atom.value_swap inputs v a).symm.trans (provesDirect_sound ruled holds)
  · exact (Atom.value_swap inputs v a).symm.trans (provesDirect_sound ruled flipped)

/-- Each way a condition can hold. -/
private def Cond.ways : Cond → Ways
  | .always => [[]]
  | .atom a => [[⟨a, true⟩]]
  | .both a b => a.ways.both b.ways
  | .either a b => a.ways ++ b.ways

private theorem Cond.ways_sound : ∀ {c : Cond}, c.value inputs v = true → c.ways.Hold inputs v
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
private def passed (file : File) (names : Names) (params : List ParamDecl) (types : List String) (args : List Value) :
    Operand → Option Operand
  | .item parts => some (.item parts)
  | .is key => some (.is key)
  | .input name parts =>
    match Relations.argumentFor name params types args with
    | none => none
    | some (value, type) =>
      match sideOf file names type value with
      | none => none
      | some (.is key) => if parts.isEmpty then some (.is key) else none
      | some o => some (o.follow (named parts))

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

/-- Whether every item a condition is about is one a called function's condition is about. -/
def Cond.within (cond inner : Cond) (file : File) (names : Names) (params : List ParamDecl) (types : List String)
    (args : List Value) : Bool :=
  cond.ways.all fun known => inner.shown known (passed file names params types args)

private theorem passed_sound (held : names.Hold inputs env v) {params : List ParamDecl} {types : List String}
    {args : List Value} {values : List Result} (evaluated : SourceEvaluatesArgs file true env args types values)
    {o seen : Operand} (known : passed file names params types args o = some seen) :
    o.key (bindParams params values) v = seen.key inputs v := by
  cases o with
  | item => cases known; rfl
  | is => cases known; rfl
  | input name parts =>
    simp only [passed] at known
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
        have here : (Operand.input name parts).result (bindParams params values) v = a.project (named parts) := by
          simp [Operand.result, lookup]
        cases projected : a.project (named parts) with
        | none =>
          rw [projected] at there here
          have silent : ∀ {o : Operand} {env}, (∀ key, o ≠ .is key) → o.result env v = none → o.key env v = none := by
            intro o env plain none
            cases o <;> simp_all [Operand.key]
          rw [silent (by simp) here, silent ?_ there]
          intro key same
          cases o' <;> simp [Operand.follow] at same
          exact written _ rfl
        | some q =>
          rw [projected] at there here
          rw [result_key here, result_key there]

private theorem passed_gives (held : names.Hold inputs env v) {params : List ParamDecl} {types : List String}
    {args : List Value} {values : List Result} (evaluated : SourceEvaluatesArgs file true env args types values)
    {o w : Operand} {q : Result} (known : passed file names params types args o = some w)
    (whole : w.whole = true)
    (gives : o.Gives (bindParams params values) v q) : w.Gives inputs v q := by
  cases o with
  | item => cases known; exact gives
  | is key => cases known; cases key <;> exact gives
  | input name parts =>
    simp only [passed] at known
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
        | item | input => exact there

theorem passedArguments_gives (held : names.Hold inputs env v) {params : List ParamDecl} {types : List String}
    {args : List Value} {values : List Result} (evaluated : SourceEvaluatesArgs file true env args types values) :
    ∀ {os ws : List Operand} {rs : List Result}, passedArguments file names params types args os ws = true →
      AllGive (bindParams params values) v os rs → AllGive inputs v ws rs
  | [], [], [], _, _ => trivial
  | [], [], _ :: _, _, gives => by simp [AllGive] at gives
  | _ :: _, _ :: _, [], _, gives => by simp [AllGive] at gives
  | _ :: _, _ :: _, _ :: _, same, gives => by
    simp only [passedArguments, Bool.and_eq_true, decide_eq_true_eq] at same
    exact ⟨passed_gives held evaluated same.1.1 same.1.2 gives.1, passedArguments_gives held evaluated same.2 gives.2⟩
  | [], _ :: _, _, same, _ | _ :: _, [], _, same, _ => by simp [passedArguments] at same

private theorem Cond.shown_sound {outer : Operand → Option Operand} {other : Env} {known : List Fact}
    (same : ∀ {o seen}, outer o = some seen → o.key other v = seen.key inputs v)
    (facts : ∀ fact ∈ known, fact.Holds inputs v) :
    ∀ {c : Cond}, c.shown known outer = true → c.value other v = true
  | .always, _ => rfl
  | .atom a, shown => by
    simp only [Cond.shown] at shown
    split at shown <;> try contradiction
    rename_i l r left right
    have eq : a.value other v = (Atom.mk l a.signs r).value inputs v := by simp only [Atom.value, same left, same right]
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

theorem Cond.within_sound {cond inner : Cond} (held : names.Hold inputs env v) {params : List ParamDecl}
    {types : List String} {args : List Value} {values : List Result}
    (evaluated : SourceEvaluatesArgs file true env args types values)
    (ruled : cond.within inner file names params types args = true) (holds : cond.value inputs v = true) :
    inner.value (bindParams params values) v = true := by
  obtain ⟨facts, member, all⟩ := Cond.ways_sound holds
  exact Cond.shown_sound (passed_sound held evaluated) all (List.all_eq_true.mp ruled facts member)

end Buttermilk.Verification.EachCondition
