import Buttermilk.Eval

/-! Bounds for function contracts (notebook: reference/verification).
A local with unknown value still hides a global of the same name. -/

namespace Buttermilk.Verification

/-- Arithmetic in a clause uses mathematical integers. -/
def offset (c : Predicate) : Int :=
  (c.offsets.map fun o =>
    if o.subtract then -o.amount.text.toInt! else o.amount.text.toInt!).sum

def threshold (c : Predicate) : Int := c.literal.toInt! - offset c

/-- The integer values admitted by a clause. -/
def Holds (c : Predicate) (x : Int) : Prop :=
  let n := threshold c
  match c.comparison with
  | .gt => n < x
  | .ge => n ≤ x
  | .lt => x < n
  | .le => x ≤ n
  | .eq => x = n
  | .ne => x ≠ n

private def literalDescription : Nat → Value → String
  | 0, _ => "…"
  | _ + 1, .text text _ => reprStr text
  | _ + 1, .decimal digits _ => digits
  | _ + 1, .number digits _ => digits
  | _ + 1, .path name [] => name.text
  | fuel + 1, .tag tag fields =>
    tag.text ++ "(" ++ String.intercalate ", " (fields.map fun (n, v) => n.text ++ " = " ++ literalDescription fuel v) ++ ")"
  | fuel + 1, .parts fields _ =>
    "(" ++ String.intercalate ", " (fields.map fun (n, v) => n.text ++ " = " ++ literalDescription fuel v) ++ ")"
  | fuel + 1, .list values _ => "[" ++ String.intercalate ", " (values.map (literalDescription fuel)) ++ "]"
  | _, _ => "value"

def describe (c : Predicate) : String :=
  if let some (out, input) := c.fields then
    let tail := c.addend.map (fun a => s!" + {a.written.text}") |>.getD ""
    s!"{c.subject.text}.{out.text} == {(c.parameter.map (·.text)).getD ""}.{input.text}{tail}"
  else
    let op := match c.comparison with
      | .gt => ">"
      | .ge => ">="
      | .lt => "<"
      | .le => "<="
      | .eq => "=="
      | .ne => "!="
    let subject := match c.sumField, c.addend with
      | some field, some (.parameter n) => s!"{c.subject.text}.{field.text} + {n.text}"
      | _, _ => match c.field with
        | some field => String.intercalate "." (c.subject.text :: (field :: c.fieldTail).map (·.text))
        | none => c.subject.text
    let left := c.offsets.foldl (fun s o =>
      s ++ (if o.subtract then " - " else " + ") ++ o.amount.text) subject
    let right : String := match c.fieldLiteral with
      | some value => literalDescription 64 value
      | none => (c.parameter.map (·.text)).getD c.literal
    s!"{left} {op} {right}"

structure Bounds where
  lo : Int
  hi : Int
  deriving Repr

def Bounds.contains (b : Bounds) (r : Result) : Prop :=
  ∃ x, r = .number x ∧ b.lo ≤ x ∧ x ≤ b.hi

/-- A guarantee can bound either or both endpoints. -/
structure Evidence where
  lo : Option Int
  hi : Option Int
  excluded : Option Int := none
  deriving Repr

def Bounds.evidence (b : Bounds) : Evidence := { lo := some b.lo, hi := some b.hi }

def Evidence.contains (b : Evidence) (x : Int) : Prop :=
  (∀ lo, b.lo = some lo → lo ≤ x) ∧ (∀ hi, b.hi = some hi → x ≤ hi) ∧
    (∀ n, b.excluded = some n → x ≠ n)

def clauseEvidence (c : Predicate) : Evidence :=
  let n := threshold c
  match c.comparison with
  | .gt => { lo := some (n + 1), hi := none }
  | .ge => { lo := some n, hi := none }
  | .lt => { lo := none, hi := some (n - 1) }
  | .le => { lo := none, hi := some n }
  | .eq => { lo := some n, hi := some n }
  | .ne => { lo := none, hi := none, excluded := some n }

theorem clauseEvidence_iff (c : Predicate) (x : Int) :
    (clauseEvidence c).contains x ↔ Holds c x := by
  cases h : c.comparison <;> simp [clauseEvidence, Evidence.contains, Holds, h] <;> omega

def Evidence.proves (b : Evidence) (c : Predicate) : Bool :=
  let n := threshold c
  match c.comparison with
  | .gt => b.lo.any (fun lo => n < lo)
  | .ge => b.lo.any (fun lo => n ≤ lo)
  | .lt => b.hi.any (fun hi => hi < n)
  | .le => b.hi.any (fun hi => hi ≤ n)
  | .eq => b.lo.any (fun lo => n ≤ lo) && b.hi.any (fun hi => hi ≤ n)
  | .ne => b.lo.any (fun lo => n < lo) || b.hi.any (fun hi => hi < n) ||
      b.excluded == some n

theorem Evidence.proves_sound {b : Evidence} {c : Predicate} {x : Int}
    (h : b.proves c = true) (hx : b.contains x) : Holds c x := by
  rcases b with ⟨lo, hi, excluded⟩
  cases hc : c.comparison <;> cases lo <;> cases hi <;> cases excluded <;>
    simp [Evidence.proves, Evidence.contains, Holds, hc] at h hx ⊢ <;> omega

theorem Bounds.evidence_contains {b : Bounds} {x : Int} (lo : b.lo ≤ x) (hi : x ≤ b.hi) :
    b.evidence.contains x := by
  simpa [Bounds.evidence, Evidence.contains] using And.intro lo hi

/-- Intersect the declared bounds with the signed integer range. -/
def input (representation : String) : List Predicate → Bounds
  | [] => ⟨integerMin representation, integerMax representation⟩
  | c :: rest =>
    let bounds := input representation rest
    let limits := clauseEvidence c
    ⟨max bounds.lo (limits.lo.getD bounds.lo), min bounds.hi (limits.hi.getD bounds.hi)⟩

def Admitted (representation : String) (pre : List Predicate) (x : Int) : Prop :=
  integerMin representation ≤ x ∧ x ≤ integerMax representation ∧ ∀ c ∈ pre, Holds c x

theorem input_contains {representation : String} {pre : List Predicate} {x : Int}
    (h : Admitted representation pre x) : (input representation pre).contains (.number x) := by
  induction pre with
  | nil => simpa [Admitted, Bounds.contains, input] using h
  | cons c rest ih =>
    obtain ⟨_, eq, lo, hi⟩ := ih ⟨h.1, h.2.1, fun d hd => h.2.2 d (List.mem_cons_of_mem _ hd)⟩
    cases eq
    have clause := (clauseEvidence_iff c x).mpr (h.2.2 c (by simp))
    refine ⟨x, rfl, ?_, ?_⟩
    · cases hl : (clauseEvidence c).lo with
      | none => simpa [input, hl] using lo
      | some n =>
        have hn := clause.1 n hl
        simp [input, hl]
        omega
    · cases hh : (clauseEvidence c).hi with
      | none => simpa [input, hh] using hi
      | some n =>
        have hn := clause.2.1 n hh
        simp [input, hh]
        omega

abbrev Scope := List (String × Option Bounds)
abbrev Env := List (String × Result)

/-- Known names have the stated bounds. An absent name is absent at runtime too. -/
def Models (s : Scope) (env : Env) : Prop :=
  ∀ n, match s.lookup n with
    | none => env.lookup n = none
    | some none => True
    | some (some b) => ∃ r, env.lookup n = some r ∧ b.contains r

theorem empty_models : Models [] [] := by intro n; simp

theorem Models.bind {s : Scope} {env : Env} (h : Models s env) (n : String)
    {r : Result} {b : Option Bounds} (hb : ∀ i, b = some i → i.contains r) :
    Models ((n, b) :: s) ((n, r) :: env) := by
  intro k
  by_cases hk : k = n
  · subst k
    cases b <;> simp_all
  · have hne : (k == n) = false := by simpa using hk
    simpa only [List.lookup_cons, hne] using h k

/-- Known ranges of record fields: `square.side` from 0 to 100 (notebook:
reference/verification, "A field's range"). -/
theorem projectNames {r : Result} {a b : List Name} (same : a.map Name.text = b.map Name.text) :
    r.project a = r.project b := by
  induction a generalizing b r with
  | nil => cases b <;> simp_all
  | cons first rest ih =>
    cases b with
    | nil => simp at same
    | cons other tail =>
      simp only [List.map_cons, List.cons.injEq] at same
      have tailEq : ∀ value : Result, value.project rest = value.project tail := fun _ => ih same.2
      cases r <;> simp [Result.project, same.1, tailEq]
      all_goals
        repeat' split <;> simp_all only [tailEq]

abbrev FieldScope := String → List String → Option Bounds

/-- No field range is known. -/
def noFields : FieldScope := fun _ _ => none

/-- Each known field range holds for the visible binding of its record. -/
def FieldModels (fields : FieldScope) (env : Env) : Prop :=
  ∀ root field b, fields root field = some b →
    ∃ record x, env.lookup root = some record ∧
      (∀ parts : List Name, parts.map Name.text = field → record.project parts = some (.number x)) ∧
      b.lo ≤ x ∧ x ≤ b.hi

theorem FieldModels.nil (env : Env) : FieldModels noFields env := by
  intro _ _ _ h
  simp [noFields] at h

/-- Rebinding a name forgets what was known of its fields. -/
def FieldScope.forget (fields : FieldScope) (name : String) : FieldScope :=
  fun root field => if root = name then none else fields root field

theorem FieldModels.bind {fields : FieldScope} {env : Env} (h : FieldModels fields env)
    (name : String) (r : Result) : FieldModels (fields.forget name) ((name, r) :: env) := by
  intro root field b known
  by_cases same : root = name
  · simp [FieldScope.forget, same] at known
  · have kept : fields root field = some b := by simpa [FieldScope.forget, same] using known
    have different : (root == name) = false := by simpa using same
    obtain ⟨record, x, found, projected, lo, hi⟩ := h root field b kept
    exact ⟨record, x, by simpa only [List.lookup_cons, different] using found, projected, lo, hi⟩

/-- Resolve only literals and aliases. Each jump to a global consumes one
declaration of fuel and drops local bindings. Acyclic aliases need no more. -/
def atom (file : File) (s : Scope) (fields : FieldScope) : Nat → Value → String → Option Bounds
  | _, .number text _, _ => some ⟨text.toInt!, text.toInt!⟩
  | _, .path n (field :: rest), _ => fields n.text ((field :: rest).map Name.text)
  | fuel, .path n [], ty =>
    if (choiceOf? file ty n.text).isSome then none else
    match s.lookup n.text with
    | some b => b
    | none =>
      match fuel, file.values.find? (·.name.text == n.text) with
      | k + 1, some v => atom file [] noFields k v.value v.type.text
      | _, _ => none
  | _, _, _ => none
termination_by fuel _ _ => fuel

/-- Every evaluation of an accepted literal or alias is in the inferred bounds. -/
theorem atom_sound {file : File} {s : Scope} {fields : FieldScope} {env : Env} {v : Value} {ty : String}
    {r : Result} {b : Bounds} {withMatch : Bool} (hs : Models s env) (hf : FieldModels fields env) (fuel : Nat)
    (ha : atom file s fields fuel v ty = some b) (he : SourceEvaluates file withMatch env v ty r) :
    b.contains r := by
  induction fuel using Nat.strongRecOn generalizing s fields env v ty r with
  | ind fuel ih =>
    cases he <;> try (simp only [atom] at ha; contradiction)
    case number =>
      simp only [atom, Option.some.injEq] at ha
      subst b
      simp [Bounds.contains]
    case tagAlone h => rw [atom.eq_def] at ha; simp [h] at ha
    case param head parts a hl hn hp _ =>
      cases parts with
      | cons field rest =>
        simp only [atom] at ha
        obtain ⟨record, x, found, projected, lo, hi⟩ := hf _ _ _ ha
        rw [found] at hl
        cases hl
        rw [projected (field :: rest) rfl] at hp
        cases hp
        exact ⟨x, rfl, lo, hi⟩
      | nil =>
        rw [atom.eq_def] at ha
        simp only [hn rfl, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at ha
        have hm := hs head.text
        cases h : s.lookup head.text with
        | none => simp [h, hl] at hm
        | some i =>
          simp [h] at ha
          subst i
          simp [h, hl] at hm
          simp [Result.project] at hp
          exact hp ▸ hm
    case value head parts d a hd hv hl hn hp _ =>
      cases parts with
      | cons field rest =>
        simp only [atom] at ha
        obtain ⟨record, x, found, _⟩ := hf _ _ _ ha
        rw [found] at hl
        contradiction
      | nil =>
        simp [Result.project] at hp
        subst r
        have hm := hs head.text
        cases h : s.lookup head.text with
        | some i =>
          rw [atom.eq_def] at ha
          cases i <;> simp [h, hl, hn rfl] at hm ha
        | none =>
          cases fuel with
          | zero => simp [atom, h] at ha
          | succ k =>
            simp [atom, h, hd, hn rfl] at ha
            exact ih k (by omega) empty_models (FieldModels.nil _) ha hv

end Buttermilk.Verification
