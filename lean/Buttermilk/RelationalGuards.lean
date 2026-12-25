import Buttermilk.BranchBounds

/-! Translate an ordering guard into directed comparisons between local paths.
Reachability composes comparisons, retaining whether a path has a strict link. -/
namespace Buttermilk.Verification.RelationalGuards

structure Path where
  root : String
  parts : List String
  deriving DecidableEq

def Path.names (path : Path) : List Name :=
  path.parts.map fun s => ⟨s, ⟨0, 0⟩⟩

def Path.read (path : Path) (env : Env) : Option Result :=
  (env.lookup path.root).bind (·.project path.names)

def pathOf : Value → Option Path
  | .path n parts => some ⟨n.text, parts.map Name.text⟩
  | _ => none

structure Edge where
  left : Path
  right : Path
  strict : Bool
  deriving DecidableEq

def ordered (strict : Bool) (x y : Int) : Prop :=
  if strict then x < y else x ≤ y

def Edge.holds (edge : Edge) (env : Env) : Prop :=
  ∃ x y, edge.left.read env = some (.number x) ∧ edge.right.read env = some (.number y) ∧ ordered edge.strict x y

structure State where
  edges : List Edge := []
  aliases : List (String × Path) := []
  /-- What a comparison with a literal said of a value: `task.hours > 0`. -/
  limits : List (Path × Comparison × Int) := []

def canonical (state : State) (path : Path) : Path :=
  match state.aliases.lookup path.root with
  | some source => ⟨source.root, source.parts ++ path.parts⟩
  | none => path

def AliasModels (state : State) (env : Env) : Prop :=
  ∀ root source, (root, source) ∈ state.aliases →
    ∀ parts, (Path.mk root parts).read env = (Path.mk source.root (source.parts ++ parts)).read env

def Models (state : State) (env : Env) : Prop :=
  (∀ edge ∈ state.edges, edge.holds env) ∧ AliasModels state env

def compare (op : Comparison) (x y : Int) : Bool :=
  match op with
  | .lt => decide (x < y) | .le => decide (x ≤ y)
  | .gt => decide (x > y) | .ge => decide (x ≥ y)
  | .eq => decide (x = y) | .ne => decide (x ≠ y)

/-- Each limit holds of the number its path reads. Nothing is assumed of that number's
size, so a field stored as `int` has only the ends its comparisons gave. -/
def Limited (state : State) (env : Env) : Prop :=
  ∀ path op n, (path, op, n) ∈ state.limits →
    ∃ x, path.read env = some (.number x) ∧ compare op x n = true

theorem canonical_read {state : State} {env : Env} (models : AliasModels state env) (path : Path) :
    (canonical state path).read env = path.read env := by
  unfold canonical
  split
  · rename_i source found
    obtain ⟨before, after, list, _⟩ := List.lookup_eq_some_iff.mp found
    exact (models _ _ (by rw [list]; simp) _).symm
  · rfl

def forget (state : State) (name : String) : State :=
  { edges := state.edges.filter fun e => e.left.root != name && e.right.root != name
    aliases := state.aliases.filter fun (alias, source) => alias != name && source.root != name
    limits := state.limits.filter fun (path, _) => path.root != name }

def bindAlias (file : File) (visible : GuardScope) (state : State) (name ty : Name) (value : Value) : State :=
  let next := forget state name.text
  match pathOf value with
  | some path =>
    if (visible.lookup path.root).isSome && (choiceOf? file ty.text path.root).isNone then
      let source := canonical state path
      if source.root != name.text then { next with aliases := (name.text, source) :: next.aliases }
      else next
    else next
  | none => next

private def guardEdges (op : Op) (taken : Bool) (a b : Path) : List Edge :=
  match op, taken with
  | .less, true | .greaterEqual, false => [⟨a, b, true⟩]
  | .lessEqual, true | .greater, false => [⟨a, b, false⟩]
  | .greater, true | .lessEqual, false => [⟨b, a, true⟩]
  | .greaterEqual, true | .less, false => [⟨b, a, false⟩]
  | .equal, true | .notEqual, false => [⟨a, b, false⟩, ⟨b, a, false⟩]
  | _, _ => []

private def guardFacts (file : File) (visible : GuardScope) (state : State) (fact : BranchFact) : List Edge :=
  match pathOf fact.left, pathOf fact.right with
  | some a, some b =>
    if (visible.lookup a.root).isSome && (visible.lookup b.root).isSome && intBacked file fact.type &&
        (choiceOf? file fact.type a.root).isNone && (choiceOf? file fact.type b.root).isNone then
      guardEdges fact.op fact.taken (canonical state a) (canonical state b)
    else []
  | _, _ => []

private def outcome (op : Op) (taken : Bool) : Option Comparison :=
  match op, taken with
  | .less, true | .greaterEqual, false => some .lt
  | .lessEqual, true | .greater, false => some .le
  | .greater, true | .lessEqual, false => some .gt
  | .greaterEqual, true | .less, false => some .ge
  | .equal, true | .notEqual, false => some .eq
  | .notEqual, true | .equal, false => some .ne
  | _, _ => none

private theorem outcome_sound {op : Op} {taken : Bool} {comparison : Comparison} {x n : Int}
    (known : outcome op taken = some comparison) (decision : op.test (.number x) (.number n) = taken) :
    compare comparison x n = true := by
  cases op <;> cases taken <;> simp [outcome] at known <;>
    subst comparison <;> simp [compare, Op.test] at * <;> omega

private def literalLimits (file : File) (visible : GuardScope) (state : State) (fact : BranchFact) :
    List (Path × Comparison × Int) :=
  let limit := fun (head : Name) (parts : List Name) (op : Op) (digits : String) =>
    if (visible.lookup head.text).isSome && intBacked file fact.type &&
        (choiceOf? file fact.type head.text).isNone then
      (outcome op fact.taken).toList.map fun comparison =>
        (canonical state ⟨head.text, parts.map Name.text⟩, comparison, digits.toInt!)
    else []
  match fact.left, fact.right with
  | .path head parts, .number digits _ => limit head parts fact.op digits
  | .number digits _, .path head parts => limit head parts (reversed fact.op) digits
  | _, _ => []

private def refineFact (file : File) (visible : GuardScope) (state : State) (fact : BranchFact) : State :=
  { state with
    edges := (guardFacts file visible state fact).filter (!state.edges.contains ·) ++ state.edges
    limits := (literalLimits file visible state fact).filter (!state.limits.contains ·) ++ state.limits }

/-- Remember what the comparisons behind a selected branch say of two values, or of
one value and a literal. -/
def refine (file : File) (visible : GuardScope) (state : State) (ty : String)
    (op : Op) (taken : Bool) (left right : Value) : State :=
  learn (refineFact file visible) (branchFacts ty op taken right left) state

theorem project_append {r a : Result} {parts : List Name} (tail : List Name)
    (h : r.project parts = some a) : r.project (parts ++ tail) = a.project tail := by
  induction parts generalizing r with
  | nil => simp [Result.project] at h; subst r; rfl
  | cons p ps ih =>
    cases r <;> simp only [List.cons_append, Result.project] at h ⊢ <;> try contradiction
    all_goals
      repeat' split at h <;> simp_all only [↓reduceIte] <;> try contradiction
      all_goals first | rfl | apply ih; assumption

theorem read_bound_path {file : File} {env : Env} {head : Name} {parts : List Name}
    {ty : String} {r base : Result} {withMatch : Bool}
    (noChoice : choiceOf? file ty head.text = none) (bound : env.lookup head.text = some base)
    (ev : SourceEvaluates file withMatch env (.path head parts) ty r) :
    base.project parts = some r := by
  cases ev with
  | tagAlone isTag => rw [noChoice] at isTag; contradiction
  | param _ lookup projected _ => rw [bound] at lookup; cases lookup; exact projected
  | value _ missing _ _ _ _ => rw [bound] at missing; contradiction

theorem read_evaluated_path {file : File} {env : Env} {head : Name} {parts suffix : List Name}
    {ty : String} {r value : Result} {withMatch : Bool}
    (noChoice : choiceOf? file ty head.text = none)
    (known : (Path.mk head.text ((parts ++ suffix).map Name.text)).read env = some value)
    (ev : SourceEvaluates file withMatch env (.path head parts) ty r) :
    r.project suffix = some value := by
  obtain ⟨base, bound, projection⟩ := Option.bind_eq_some_iff.mp known
  have pathEq : base.project (parts ++ suffix) = some value := by
    rw [projectNames (b := (Path.mk head.text ((parts ++ suffix).map Name.text)).names)
      (by simp [Path.names, Function.comp_def])]
    exact projection
  rwa [project_append suffix (read_bound_path noChoice bound ev)] at pathEq

theorem read_bound_number {file : File} {env : Env} {head : Name} {parts : List Name}
    {ty : String} {r : Result} {withMatch : Bool}
    (numeric : intBacked file ty = true) (noChoice : choiceOf? file ty head.text = none)
    (bound : (env.lookup head.text).isSome)
    (ev : SourceEvaluates file withMatch env (.path head parts) ty r) :
    ∃ x, r = .number x ∧ (Path.mk head.text (parts.map Name.text)).read env = some (.number x) := by
  obtain ⟨base, lookup⟩ := Option.isSome_iff_exists.mp bound
  have projected := read_bound_path noChoice lookup ev
  have number : ∃ x, r = .number x := by
    cases ev with
    | tagAlone tag => rw [noChoice] at tag; contradiction
    | value _ missing _ _ _ _ => rw [lookup] at missing; contradiction
    | param _ _ _ admitted =>
      unfold intBacked at numeric
      split at numeric <;> try contradiction
      rename_i label rep limits unordered mapItems declared
      have storage : rep.text = "int" ∨ rep.text = "long" := by simpa using numeric
      cases r <;> simp_all [admitsResult]
  obtain ⟨x, rfl⟩ := number
  refine ⟨x, rfl, Option.bind_eq_some_iff.mpr ⟨base, lookup, ?_⟩⟩
  exact (projectNames (b := parts) (by simp [Path.names, Function.comp_def])).trans projected

private theorem guardFacts_sound {file : File} {visible : GuardScope} {state : State} {fact : BranchFact}
    {withMatch : Bool} {env : Env} {edge : Edge}
    (bindings : GuardModels visible env) (aliases : AliasModels state env)
    (known : edge ∈ guardFacts file visible state fact) (holds : fact.Holds file withMatch env) :
    edge.holds env := by
  obtain ⟨ty, op, taken, left, right⟩ := fact
  obtain ⟨a, b, first, second, decision⟩ := holds
  dsimp only at first second decision
  unfold guardFacts at known
  cases left <;> try (simp [pathOf] at known; done)
  case path n parts =>
    cases right <;> try (simp [pathOf] at known; done)
    case path m suffix =>
      simp only [pathOf] at known
      split at known <;> try (simp at known; done)
      rename_i accepted
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at accepted
      obtain ⟨⟨⟨⟨leftLocal, rightLocal⟩, numeric⟩, noLeft⟩, noRight⟩ := accepted
      have existsBinding (head : Name) (localPath : (visible.lookup head.text).isSome) :
          (env.lookup head.text).isSome := by
        obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp localPath
        exact Option.isSome_iff_exists.mpr (bindings _ _ ht)
      obtain ⟨x, rfl, l⟩ := read_bound_number numeric noLeft (existsBinding _ leftLocal) first
      obtain ⟨y, rfl, r⟩ := read_bound_number numeric noRight (existsBinding _ rightLocal) second
      have lx := (canonical_read aliases _).trans l
      have ry := (canonical_read aliases _).trans r
      cases op <;> cases taken <;> simp [guardEdges, Op.test] at known decision
      all_goals
        first
        | subst edge
          first
          | exact ⟨x, y, lx, ry, by simp [ordered]; omega⟩
          | exact ⟨y, x, ry, lx, by simp [ordered]; omega⟩
        | rcases known with same | same <;> subst edge
          · exact ⟨x, y, lx, ry, by simp [ordered]; omega⟩
          · exact ⟨y, x, ry, lx, by simp [ordered]; omega⟩

theorem refine_sound {file : File} {visible : GuardScope} {state : State} {ty : String}
    {op : Op} {taken withMatch : Bool} {left right : Value} {env : Env} {a b : Result}
    (models : Models state env) (bindings : GuardModels visible env)
    (first : SourceEvaluates file withMatch env left ty a)
    (second : SourceEvaluates file withMatch env right ty b)
    (decision : op.test a b = taken) :
    Models (refine file visible state ty op taken left right) env := by
  refine learn_sound (models := fun s => Models s env) (branchFacts_sound left first second decision) models ?_
  intro state fact models holds
  refine ⟨?_, models.2⟩
  intro e member
  rcases List.mem_append.mp member with added | previous
  · exact guardFacts_sound bindings models.2 (List.mem_filter.mp added).1 holds
  · exact models.1 e previous

private theorem literalLimits_sound {file : File} {visible : GuardScope} {state : State} {fact : BranchFact}
    {withMatch : Bool} {env : Env} {path : Path} {comparison : Comparison} {n : Int}
    (bindings : GuardModels visible env) (aliases : AliasModels state env)
    (known : (path, comparison, n) ∈ literalLimits file visible state fact) (holds : fact.Holds file withMatch env) :
    ∃ x, path.read env = some (.number x) ∧ compare comparison x n = true := by
  obtain ⟨ty, op, taken, left, right⟩ := fact
  obtain ⟨a, b, first, second, decision⟩ := holds
  dsimp only at first second decision
  unfold literalLimits at known
  dsimp only at known
  split at known
  all_goals try (simp at known; done)
  all_goals
    split at known <;> try (simp at known; done)
    rename_i accepted
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at accepted
    obtain ⟨⟨visibleHead, numeric⟩, noChoice⟩ := accepted
    obtain ⟨found, settled, same⟩ := List.mem_map.mp known
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl, rfl⟩ := same
    rw [Option.mem_toList] at settled
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp visibleHead
    have bound := Option.isSome_iff_exists.mpr (bindings _ _ ht)
  · obtain ⟨x, rfl, read⟩ := read_bound_number numeric noChoice bound first
    cases second
    exact ⟨x, (canonical_read aliases _).trans read, outcome_sound settled decision⟩
  · obtain ⟨x, rfl, read⟩ := read_bound_number numeric noChoice bound second
    cases first
    refine ⟨x, (canonical_read aliases _).trans read, outcome_sound settled ?_⟩
    have compares : op.isComparison = true := by
      cases op <;> cases taken <;> simp_all [outcome, reversed, Op.isComparison, Op.isOrdering, Op.isEquality]
    exact (reversed_test compares _ _).trans decision

theorem refine_limited {file : File} {visible : GuardScope} {state : State} {ty : String}
    {op : Op} {taken withMatch : Bool} {left right : Value} {env : Env} {a b : Result}
    (models : Limited state env) (aliases : AliasModels state env) (bindings : GuardModels visible env)
    (first : SourceEvaluates file withMatch env left ty a)
    (second : SourceEvaluates file withMatch env right ty b)
    (decision : op.test a b = taken) :
    Limited (refine file visible state ty op taken left right) env := by
  refine (learn_sound (models := fun s => Limited s env ∧ AliasModels s env)
    (branchFacts_sound left first second decision) ⟨models, aliases⟩ ?_).1
  intro state fact ⟨models, aliases⟩ holds
  refine ⟨?_, aliases⟩
  intro path op n member
  rcases List.mem_append.mp member with added | previous
  · exact literalLimits_sound bindings aliases (List.mem_filter.mp added).1 holds
  · exact models path op n previous

private theorem Path.read_bind {env : Env} {path : Path} {name : String} {r : Result}
    (different : path.root ≠ name) : path.read ((name, r) :: env) = path.read env := by
  simp [Path.read, List.lookup_cons, beq_eq_false_iff_ne.mpr different]

theorem forget_sound {state : State} {env : Env} {name : String} {r : Result}
    (models : Models state env) : Models (forget state name) ((name, r) :: env) := by
  constructor
  · intro e mem
    have filtered := List.mem_filter.mp mem
    have retained : e.left.root ≠ name ∧ e.right.root ≠ name := by simpa using filtered.2
    obtain ⟨x, y, left, right, order⟩ := models.1 e filtered.1
    exact ⟨x, y, (Path.read_bind retained.1).trans left, (Path.read_bind retained.2).trans right, order⟩
  · intro root source mem parts
    have filtered := List.mem_filter.mp mem
    have retained : root ≠ name ∧ source.root ≠ name := by simpa using filtered.2
    rw [Path.read_bind (path := ⟨root, parts⟩) retained.1,
        Path.read_bind (path := ⟨source.root, source.parts ++ parts⟩) retained.2]
    exact models.2 root source filtered.1 parts

theorem forget_limited {state : State} {env : Env} {name : String} {r : Result}
    (models : Limited state env) : Limited (forget state name) ((name, r) :: env) := by
  intro path op n member
  have filtered := List.mem_filter.mp member
  obtain ⟨x, read, holds⟩ := models path op n filtered.1
  exact ⟨x, (Path.read_bind (by simpa using filtered.2)).trans read, holds⟩

theorem bindAlias_limited {file : File} {visible : GuardScope} {state : State} {env : Env}
    {name ty : Name} {value : Value} {r : Result} (models : Limited state env) :
    Limited (bindAlias file visible state name ty value) ((name.text, r) :: env) := by
  have forgotten : Limited (forget state name.text) ((name.text, r) :: env) := forget_limited models
  unfold bindAlias
  dsimp only
  repeat' split
  all_goals exact forgotten

/-- What comparisons with literals said of the value at this path. -/
def limitsAt (state : State) (path : Path) : List (Comparison × Int) :=
  state.limits.filterMap fun (source, limit) => if source = canonical state path then some limit else none

theorem limitsAt_sound {state : State} {env : Env} {path : Path} {op : Comparison} {n : Int}
    (models : Limited state env) (aliases : AliasModels state env) (known : (op, n) ∈ limitsAt state path) :
    ∃ x, path.read env = some (.number x) ∧ compare op x n = true := by
  obtain ⟨⟨source, limit⟩, member, found⟩ := List.mem_filterMap.mp known
  dsimp only at found
  split at found <;> try contradiction
  rename_i same
  cases found
  obtain ⟨x, read, holds⟩ := models source op n member
  exact ⟨x, (canonical_read aliases path).symm.trans (same ▸ read), holds⟩

theorem bindAlias_sound {file : File} {visible : GuardScope} {state : State} {env : Env}
    {name ty : Name} {value : Value} {r : Result} {withMatch : Bool}
    (models : Models state env) (bindings : GuardModels visible env)
    (ev : SourceEvaluates file withMatch env value ty.text r) :
    Models (bindAlias file visible state name ty value) ((name.text, r) :: env) := by
  have forgotten := forget_sound (name := name.text) (r := r) models
  unfold bindAlias
  dsimp only
  split
  · rename_i path found
    split
    · rename_i accepted
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at accepted
      split
      · rename_i fresh
        have distinct : (canonical state path).root ≠ name.text := by simpa using fresh
        refine ⟨forgotten.1, ?_⟩
        intro root source mem parts
        rcases List.mem_cons.mp mem with same | previous
        · cases same
          cases value <;> try contradiction
          case path head suffix =>
            cases found
            obtain ⟨recordType, declared⟩ := Option.isSome_iff_exists.mp accepted.1
            obtain ⟨base, bound⟩ := bindings _ _ declared
            have projected := read_bound_path accepted.2 bound ev
            have canonicalPath := canonical_read models.2 (Path.mk head.text (suffix.map Name.text ++ parts))
            have extended : canonical state ⟨head.text, suffix.map Name.text ++ parts⟩ =
                ⟨(canonical state ⟨head.text, suffix.map Name.text⟩).root,
                 (canonical state ⟨head.text, suffix.map Name.text⟩).parts ++ parts⟩ := by
              cases alias : state.aliases.lookup head.text <;> simp [canonical, alias, List.append_assoc]
            have stable : (canonical state ⟨head.text, suffix.map Name.text ++ parts⟩).root ≠ name.text := by
              rw [extended]
              exact distinct
            rw [← extended, Path.read_bind stable, canonicalPath]
            simp only [Path.read, Path.names, List.lookup_cons, beq_self_eq_true, Option.bind_some, bound, List.map_append]
            rw [← project_append _ projected]
            exact projectNames (by simp [Function.comp_def])
        · exact forgotten.2 _ _ previous _
      · exact forgotten
    · exact forgotten
  · exact forgotten

private abbrev Reach := Path × Bool

private def extend (edges : List Edge) (seen : List Reach) : List Reach :=
  seen ++ edges.flatMap fun edge =>
    [false, true].filterMap fun strict =>
      if seen.contains (edge.left, strict) then some (edge.right, strict || edge.strict) else none

private def reachable (edges : List Edge) : Nat → List Reach → List Reach
  | 0, seen => seen
  | n + 1, seen =>
    let expanded := (extend edges seen).eraseDups
    if expanded == seen then seen else reachable edges n expanded

private def hasOrder (state : State) (a b : Path) (strict : Bool) : Bool :=
  let seen := reachable state.edges (2 * state.edges.length) [(a, false)]
  seen.contains (b, true) || (!strict && seen.contains (b, false))

private def provesOrder (state : State) (a b : Path) (op : Comparison) : Bool :=
  let a := canonical state a
  let b := canonical state b
  match op with
  | .lt => hasOrder state a b true
  | .le => hasOrder state a b false
  | .gt => hasOrder state b a true
  | .ge => hasOrder state b a false
  | .eq => hasOrder state a b false && hasOrder state b a false
  | .ne => hasOrder state a b true || hasOrder state b a true

private theorem ordered_trans (a b : Bool) {x y z : Int}
    (first : ordered a x y) (second : ordered b y z) : ordered (a || b) x z := by
  cases a <;> cases b <;> simp [ordered] at * <;> omega

private def ReachHolds (env : Env) (x : Int) (item : Reach) : Prop :=
  ∃ y, item.1.read env = some (.number y) ∧ ordered item.2 x y

private theorem extend_sound {edges : List Edge} {seen : List Reach} {env : Env} {x : Int}
    (models : ∀ e ∈ edges, e.holds env) (known : ∀ item ∈ seen, ReachHolds env x item)
    (item : Reach) (mem : item ∈ extend edges seen) : ReachHolds env x item := by
  simp only [extend, List.mem_append, List.mem_flatMap] at mem
  rcases mem with before | ⟨edge, present, added⟩
  · exact known item before
  · obtain ⟨strict, _, added⟩ := List.mem_filterMap.mp added
    split at added <;> try contradiction
    rename_i previous
    cases added
    obtain ⟨middle, read, earlier⟩ := known _ (List.contains_iff_mem.mp previous)
    obtain ⟨y, z, readLeft, readRight, later⟩ := models edge present
    rw [read] at readLeft
    cases readLeft
    exact ⟨z, readRight, ordered_trans strict edge.strict earlier later⟩

private theorem reachable_sound {edges : List Edge} {env : Env} {x : Int}
    (models : ∀ e ∈ edges, e.holds env) :
    ∀ {n seen}, (∀ item ∈ seen, ReachHolds env x item) →
      ∀ item ∈ reachable edges n seen, ReachHolds env x item
  | 0, _, known, item, mem => known item mem
  | n + 1, seen, known, item, mem => by
    simp only [reachable] at mem
    split at mem
    · exact known item mem
    · exact reachable_sound models (fun p hp => extend_sound models known p (by simpa using hp)) item mem

private theorem hasOrder_sound {state : State} {env : Env} {a b : Path} {x y : Int} {strict : Bool}
    (models : ∀ e ∈ state.edges, e.holds env)
    (checked : hasOrder state a b strict = true)
    (left : a.read env = some (.number x)) (right : b.read env = some (.number y)) :
    ordered strict x y := by
  unfold hasOrder at checked
  dsimp only at checked
  simp only [Bool.or_eq_true, Bool.and_eq_true, List.contains_iff_mem] at checked
  have starts : ∀ p ∈ [(a, false)], ReachHolds env x p := by
    intro p hp
    cases List.mem_singleton.mp hp
    exact ⟨x, left, by simp [ordered]⟩
  rcases checked with yes | ⟨weak, yes⟩
  · obtain ⟨z, read, holds⟩ := reachable_sound models starts _ yes
    rw [right] at read
    cases read
    cases strict <;> simp [ordered] at * <;> omega
  · obtain ⟨z, read, holds⟩ := reachable_sound models starts _ yes
    rw [right] at read
    cases read
    cases strict <;> simp_all [ordered]

/-- Translate a checked comparison into its ordering links. An equality
contributes both directions, while a disequality alone supplies no order. -/
def comparisonEdges (op : Comparison) (left right : Path) : List Edge :=
  match op with
  | .lt => [⟨left, right, true⟩]
  | .le => [⟨left, right, false⟩]
  | .gt => [⟨right, left, true⟩]
  | .ge => [⟨right, left, false⟩]
  | .eq => [⟨left, right, false⟩, ⟨right, left, false⟩]
  | .ne => []

theorem comparisonEdges_sound {op : Comparison} {left right : Path} {edge : Edge}
    {env : Env} {x y : Int} (first : left.read env = some (.number x))
    (second : right.read env = some (.number y))
    (checked : compare op x y = true) (member : edge ∈ comparisonEdges op left right) :
    edge.holds env := by
  cases op <;> simp [comparisonEdges, compare] at member checked
  all_goals
    first
    | rcases member with forward | backward <;> subst edge
      · exact ⟨x, y, first, second, by simp [ordered, checked]⟩
      · exact ⟨y, x, second, first, by simp [ordered, checked]⟩
    | subst edge
      first
      | exact ⟨x, y, first, second, by simpa [ordered] using checked⟩
      | exact ⟨y, x, second, first, by simpa [ordered] using checked⟩

private theorem provesOrder_sound {state : State} {env : Env} {a b : Path} {op : Comparison} {x y : Int}
    (models : Models state env) (checked : provesOrder state a b op = true)
    (left : a.read env = some (.number x)) (right : b.read env = some (.number y)) :
    compare op x y = true := by
  have al := (canonical_read models.2 a).trans left
  have br := (canonical_read models.2 b).trans right
  cases op <;> simp only [provesOrder, compare, decide_eq_true_eq, Bool.and_eq_true, Bool.or_eq_true] at checked ⊢
  case lt => exact hasOrder_sound models.1 checked al br
  case le => exact hasOrder_sound models.1 checked al br
  case gt => exact hasOrder_sound models.1 checked br al
  case ge => exact hasOrder_sound models.1 checked br al
  case eq =>
    exact Int.le_antisymm (hasOrder_sound models.1 checked.1 al br) (hasOrder_sound models.1 checked.2 br al)
  case ne =>
    rcases checked with ab | ba
    · exact Int.ne_of_lt (hasOrder_sound models.1 ab al br)
    · exact Int.ne_of_gt (hasOrder_sound models.1 ba br al)

private def touches (state : State) (path : Path) : Bool :=
  state.edges.any fun e => e.left == path || e.right == path

def proves (state : State) (a b : Path) (op : Comparison) : Bool :=
  touches state (canonical state a) && touches state (canonical state b) && provesOrder state a b op

private theorem touches_sound {state : State} {env : Env} {path : Path}
    (models : Models state env) (found : touches state (canonical state path) = true) :
    ∃ x, path.read env = some (.number x) := by
  obtain ⟨edge, mem, same⟩ := List.any_eq_true.mp found
  simp only [Bool.or_eq_true, beq_iff_eq] at same
  obtain ⟨x, y, left, right, _⟩ := models.1 edge mem
  rw [← canonical_read models.2 path]
  rcases same with same | same
  · exact ⟨x, same ▸ left⟩
  · exact ⟨y, same ▸ right⟩

theorem proves_sound {state : State} {env : Env} {a b : Path} {op : Comparison}
    (models : Models state env) (checked : proves state a b op = true) :
    ∃ x y, a.read env = some (.number x) ∧ b.read env = some (.number y) ∧ compare op x y = true := by
  simp only [proves, Bool.and_eq_true] at checked
  obtain ⟨x, left⟩ := touches_sound models checked.1.1
  obtain ⟨y, right⟩ := touches_sound models checked.1.2
  exact ⟨x, y, left, right, provesOrder_sound models checked.2 left right⟩


def fieldSite (field : Name) : List (Name × Value) → List String → Option (Value × String)
  | (name, value) :: more, ty :: rest =>
    if name.text == field.text then some (value, ty) else fieldSite field more rest
  | _, _ => none

theorem fieldSite_sound {file : File} {env : Env} {field : Name} {value : Value} {ty : String} :
    ∀ {written types stored}, SourceEvaluatesFields file true env written types stored →
      fieldSite field written types = some (value, ty) →
      ∃ part, stored.lookup field.text = some part ∧ SourceEvaluates file true env value ty part
  | _, _, _, .nil, checked => by simp [fieldSite] at checked
  | _, _, _, @SourceEvaluatesFields.cons _ _ _ name v tail t ts r rest first more, checked => by
    unfold fieldSite at checked
    split at checked
    · rename_i same
      cases checked
      exact ⟨r, by simp [beq_iff_eq.mp same], first⟩
    · rename_i apart
      obtain ⟨part, read, ev⟩ := fieldSite_sound more checked
      exact ⟨part, by simp [List.lookup_cons, BEq.comm (a := field.text), apart, read], ev⟩

end Buttermilk.Verification.RelationalGuards
