import Buttermilk.IR

/-! Symbolic values retain projections of one platform reply as it passes
through local bindings, record construction, matches, and pure functions. -/
namespace Buttermilk.Verification.ReplyFlow

open IR

abbrev Path := List String
abbrev Tags := List (Path × String)

def part (value : Result) (key : String) : Option Result :=
  match value with
  | .parts fields | .tag _ fields => fields.lookup key
  | .list items =>
    if key == "count" then some (.number items.length)
    else if key == "first" then items.head? else none
  | _ => none

def project (value : Result) : Path → Option Result
  | [] => some value
  | key :: rest => (part value key).bind (project · rest)

/-- Facts select reply occurrences by the tags at the specified paths. -/
def Fits (tags : Tags) (reply : Result) : Prop :=
  ∀ path tag, tags.lookup path = some tag → ∃ fields, project reply path = some (.tag tag fields)

inductive Value where
  | unknown
  | origin (path : Path)
  | record (fields : List (String × Value))
  | choice (tag : String) (fields : List (String × Value))
  | listSize (count : Nat)
  deriving Repr

mutual
private def Value.decEq : (a b : Value) → Decidable (a = b)
  | .unknown, .unknown => isTrue rfl
  | .origin a, .origin b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun eq => by cases eq; exact h rfl
  | .listSize a, .listSize b =>
    if h : a = b then isTrue (h ▸ rfl) else isFalse fun eq => by cases eq; exact h rfl
  | .record a, .record b =>
    match Value.fieldsEq a b with
    | isTrue h => isTrue (h ▸ rfl)
    | isFalse h => isFalse fun eq => by cases eq; exact h rfl
  | .choice a fs, .choice b gs =>
    if h : a = b then
      match Value.fieldsEq fs gs with
      | isTrue same => isTrue (h ▸ same ▸ rfl)
      | isFalse diff => isFalse fun eq => by cases eq; exact diff rfl
    else isFalse fun eq => by cases eq; exact h rfl
  | .unknown, .origin _ | .unknown, .record _ | .unknown, .choice .. |
    .origin _, .unknown | .origin _, .record _ | .origin _, .choice .. |
    .record _, .unknown | .record _, .origin _ | .record _, .choice .. |
    .choice .., .unknown | .choice .., .origin _ | .choice .., .record _ |
    .listSize _, .unknown | .listSize _, .origin _ | .listSize _, .record _ | .listSize _, .choice .. |
    .unknown, .listSize _ | .origin _, .listSize _ | .record _, .listSize _ | .choice .., .listSize _ =>
    isFalse fun eq => by cases eq

private def Value.fieldsEq : (a b : List (String × Value)) → Decidable (a = b)
  | [], [] => isTrue rfl
  | [], _ :: _ | _ :: _, [] => isFalse fun eq => by cases eq
  | (name, v) :: vs, (other, r) :: rs =>
    if h : name = other then
      match Value.decEq v r, Value.fieldsEq vs rs with
      | isTrue first, isTrue rest => isTrue (h ▸ first ▸ rest ▸ rfl)
      | isFalse first, _ => isFalse fun eq => by cases eq; exact first rfl
      | _, isFalse rest => isFalse fun eq => by cases eq; exact rest rfl
    else isFalse fun eq => by cases eq; exact h rfl
end

instance : DecidableEq Value := Value.decEq

abbrev Scope := List (String × Value)
abbrev Env := List (String × Result)

mutual
inductive Models (reply : Result) : Value → Result → Prop where
  | unknown : Models reply .unknown r
  | origin : project reply path = some r → Models reply (.origin path) r
  | record : FieldsModel reply fields values → Models reply (.record fields) (.parts values)
  | choice : FieldsModel reply fields values → Models reply (.choice tag fields) (.tag tag values)
  | listSize : items.length = count → Models reply (.listSize count) (.list items)

inductive FieldsModel (reply : Result) : List (String × Value) → List (String × Result) → Prop where
  | nil : FieldsModel reply [] []
  | cons : Models reply v r → FieldsModel reply vs rs →
      FieldsModel reply ((key, v) :: vs) ((key, r) :: rs)
end

def ScopeModels (reply : Result) (scope : Scope) (env : Env) : Prop :=
  ∀ name v, scope.lookup name = some v → ∃ r, env.lookup name = some r ∧ Models reply v r

theorem ScopeModels.empty : ScopeModels reply [] env := by simp [ScopeModels]

theorem ScopeModels.bind {reply scope env v r} (model : ScopeModels reply scope env)
    (name : String) (found : Models reply v r) :
    ScopeModels reply ((name, v) :: scope) ((name, r) :: env) := by
  intro key value read
  by_cases eq : key = name
  · subst key
    simp at read
    cases read
    exact ⟨r, by simp, found⟩
  · have other : (key == name) = false := beq_eq_false_iff_ne.mpr eq
    obtain ⟨result, lookup, matched⟩ := model key value (by simpa only [List.lookup_cons, other] using read)
    exact ⟨result, by simpa only [List.lookup_cons, other] using lookup, matched⟩

private theorem project_append (value : Result) (a b : Path) :
    project value (a ++ b) = (project value a).bind (project · b) := by
  induction a generalizing value with
  | nil => rfl
  | cons first rest ih =>
    simp only [List.cons_append, project]
    cases eq : part value first with
    | none => rfl
    | some v => exact ih v

private def field (v : Value) (key : String) : Value :=
  match v with
  | .unknown | .listSize _ => .unknown
  | .origin path => .origin (path ++ [key])
  | .record fields | .choice _ fields => (fields.lookup key).getD .unknown

private theorem fieldsLookup {reply key result} :
    ∀ {fs rs}, FieldsModel reply fs rs → rs.lookup key = some result →
      Models reply ((fs.lookup key).getD .unknown) result
  | _, _, .nil, read => by contradiction
  | _, _, @FieldsModel.cons _ v r vs rs name first rest, read => by
    by_cases eq : key = name
    · subst key
      simp at read
      subst result
      simpa using first
    · have other : (key == name) = false := beq_eq_false_iff_ne.mpr eq
      simpa only [List.lookup_cons, other] using
        fieldsLookup rest (by simpa only [List.lookup_cons, other] using read)
termination_by structural _ _ proof _ => proof

private theorem field_sound {reply v value key r}
    (model : Models reply v value) (read : part value key = some r) :
    Models reply (field v key) r := by
  cases model with
  | unknown => exact .unknown
  | origin looked =>
    apply Models.origin
    rw [project_append, looked]
    simp [project, read]
  | record matching => exact fieldsLookup matching read
  | choice matching => exact fieldsLookup matching read
  | listSize _ => exact .unknown

def knownTag (tags : Tags) : Value → Option String
  | .choice tag _ => some tag
  | .origin path => tags.lookup path
  | _ => none

theorem knownTag_sound {tags reply v r tag}
    (fits : Fits tags reply) (model : Models reply v r) (known : knownTag tags v = some tag) :
    ∃ fields, r = .tag tag fields := by
  cases model with
  | choice _ =>
    cases known
    exact ⟨_, rfl⟩
  | origin read =>
    obtain ⟨fields, h⟩ := fits _ _ known
    rw [read] at h
    exact ⟨fields, Option.some.inj h⟩
  | _ => contradiction

mutual
def expr (p : Program) (tags : Tags) (scope : Scope) : Nat → Expr → Value
  | 0, _ => .unknown
  | fuel + 1, e =>
    let read := expr p tags scope fuel
    match e with
    | .ref .value .. => .unknown
    | .ref _ name _ => (scope.lookup name).getD .unknown
    | .part base key _ => field (read base) key
    | .tag _ tag fields => .choice tag (fields.map fun (key, value) => (key, read value))
    | .parts _ fields => .record (fields.map fun (key, value) => (key, read value))
    | .apply name args _ =>
      match p.functions.find? (·.name == name) with
      | some f => pureBody p tags ((f.params.map Prod.fst).zip (args.map read)) fuel f.steps f.returnValue
      | none => .unknown
    | _ => .unknown
termination_by fuel => fuel

def pureBody (p : Program) (tags : Tags) (scope : Scope) : Nat → List IR.Step → Expr → Value
  | 0, _, _ => .unknown
  | fuel + 1, [], ret => expr p tags scope fuel ret
  | fuel + 1, .bind name _ _ value :: rest, ret =>
    pureBody p tags ((name, expr p tags scope fuel value) :: scope) fuel rest ret
  | fuel + 1, .select name _ _ subject arms :: rest, ret =>
    match knownTag tags (expr p tags scope fuel subject) with
    | none => .unknown
    | some tag =>
      match arms.find? (·.1 == tag) with
      | none => .unknown
      | some arm =>
        let body := pureBody p tags scope fuel arm.2.1 arm.2.2
        pureBody p tags ((name, body) :: scope) fuel rest ret
  | _ + 1, _, _ => .unknown
termination_by fuel => fuel
end

private theorem abstractFields {p reply env} {read : Expr → Value}
    (sound : ∀ e r, EvalIR p env e r → Models reply (read e) r) :
    ∀ {es rs}, EvalFieldsIR p env es rs →
      FieldsModel reply (es.map fun (key, value) => (key, read value)) rs
  | _, _, .nil => .nil
  | _, _, .cons first rest => .cons (sound _ _ first) (abstractFields sound rest)
termination_by structural _ _ proof => proof

private theorem evalArgs_scope {p reply env} {read : Expr → Value}
    (sound : ∀ e r, EvalIR p env e r → Models reply (read e) r) :
    ∀ {es rs}, EvalArgsIR p env es rs → ∀ params : List (String × String),
      ScopeModels reply ((params.map Prod.fst).zip (es.map read)) (bindNames params rs)
  | _, _, .nil, [] => ScopeModels.empty
  | _, _, .nil, _ :: _ => ScopeModels.empty
  | _, _, .cons _ _, [] => ScopeModels.empty
  | _, _, .cons first rest, param :: args =>
    (evalArgs_scope sound rest args).bind param.1 (sound _ _ first)
termination_by structural _ _ proof _ => proof

private theorem bindRef_sound {reply scope} {env : Env} {name r}
    (scopeModel : ScopeModels reply scope env) (lookup : env.lookup name = some r) :
    Models reply ((scope.lookup name).getD .unknown) r := by
  cases h : scope.lookup name with
  | none => exact .unknown
  | some v =>
    obtain ⟨value, found, model⟩ := scopeModel name v h
    rw [lookup] at found
    cases found
    exact model

private theorem evalArgs_length {p env} :
    ∀ {items values}, EvalArgsIR p env items values → values.length = items.length
  | _, _, .nil => rfl
  | _, _, .cons _ rest => congrArg Nat.succ (evalArgs_length rest)
termination_by structural _ _ proof => proof

mutual
theorem expr_sound (fuel : Nat) {p tags reply scope env e r}
    (fits : Fits tags reply) (scopeModel : ScopeModels reply scope env) (ev : EvalIR p env e r) :
    Models reply (expr p tags scope fuel e) r := by
  cases fuel with
  | zero => simp only [expr]; exact .unknown
  | succ fuel =>
    cases ev with
    | «scoped» kind found =>
      rename_i kindName name type
      cases kindName with
      | value => exact False.elim (kind rfl)
      | «local» | param => simp only [expr]; exact bindRef_sound scopeModel found
    | part base found | choicePart base found =>
      simp only [expr]
      exact field_sound (expr_sound fuel fits scopeModel base) found
    | count named base =>
      simp only [expr]
      have name := beq_iff_eq.mp named
      cases name
      exact field_sound (expr_sound fuel fits scopeModel base) rfl
    | first named base =>
      simp only [expr]
      have name := beq_iff_eq.mp named
      cases name
      exact field_sound (expr_sound fuel fits scopeModel base) rfl
    | parts fields =>
      simp only [expr]
      exact .record (abstractFields (fun _ _ ev => expr_sound fuel fits scopeModel ev) fields)
    | tag fields =>
      simp only [expr]
      exact .choice (abstractFields (fun _ _ ev => expr_sound fuel fits scopeModel ev) fields)
    | apply found args body =>
      simp only [expr, found]
      exact pureBody_sound fuel fits
        (evalArgs_scope (fun _ _ ev => expr_sound fuel fits scopeModel ev) args _) body
    | _ => simp only [expr]; exact .unknown
termination_by fuel

private theorem pureBody_sound (fuel : Nat) {p tags reply scope env steps ret r}
    (fits : Fits tags reply) (scopeModel : ScopeModels reply scope env)
    (ev : EvalBodyIR p env steps ret r) : Models reply (pureBody p tags scope fuel steps ret) r := by
  cases fuel with
  | zero => simp only [pureBody]; exact .unknown
  | succ fuel =>
    cases ev with
    | ret ev =>
      simp only [pureBody]
      exact expr_sound fuel fits scopeModel ev
    | bind ev tail =>
      simp only [pureBody]
      exact pureBody_sound fuel fits (scopeModel.bind _ (expr_sound fuel fits scopeModel ev)) tail
    | select subject picked arm tail =>
      simp only [pureBody]
      split
      · exact .unknown
      · rename_i tag proof
        obtain ⟨fields, same⟩ := knownTag_sound fits (expr_sound fuel fits scopeModel subject) proof
        cases same
        rw [picked]
        exact pureBody_sound fuel fits (scopeModel.bind _ (pureBody_sound fuel fits scopeModel arm)) tail
    | fold _ _ _ _ _ => simp only [pureBody]; exact .unknown
termination_by fuel
end

-- Cardinality is needed when checking whether a later fold runs once.
-- Ordinary reply expressions still abstract unrelated collection contents.
def exprWithListSize (p : Program) (tags : Tags) (scope : Scope) (fuel : Nat) : Expr → Value
  | .list _ items => .listSize items.length
  | e => expr p tags scope fuel e

theorem exprWithListSize_sound (fuel : Nat) {p tags reply scope env e r}
    (fits : Fits tags reply) (model : ScopeModels reply scope env) (run : EvalIR p env e r) :
    Models reply (exprWithListSize p tags scope fuel e) r := by
  cases e with
  | list _ _ =>
    cases run with
    | list values => exact .listSize (evalArgs_length values)
  | _ => exact expr_sound fuel fits model run

inductive ArgsModel (reply : Result) : List Value → List Result → Prop where
  | nil : ArgsModel reply [] []
  | cons : Models reply v r → ArgsModel reply vs rs → ArgsModel reply (v :: vs) (r :: rs)

theorem allArgs_sound {p tags reply scope env} (fuel : Nat)
    (fits : Fits tags reply) (scopeModel : ScopeModels reply scope env) :
    ∀ {es rs}, EvalAllIR p env es rs → ArgsModel reply (es.map (expr p tags scope fuel)) rs
  | _, _, .nil => .nil
  | _, _, .cons first rest =>
    .cons (expr_sound fuel fits scopeModel first) (allArgs_sound fuel fits scopeModel rest)
termination_by structural _ _ proof => proof

end Buttermilk.Verification.ReplyFlow
