import Buttermilk.CallEstimate
import Buttermilk.ParameterContracts
import Buttermilk.FieldAddition
import Buttermilk.FieldRanges
import Buttermilk.RelationalGuards

/-! Check each call in its own lexical scope. A function's own requirement bounds its parameter. Other parameters and platform
answers still hide globals of the same name. -/

namespace Buttermilk.Verification

/-- Known intervals and one-sided evidence for the visible local record bindings. -/
structure RecordScope where
  interval : String → List Name → Estimate
  evidence : String → Name → Option (String × Evidence) := fun _ _ => none
  literals : LiteralFields := fun _ _ => none
  guards : GuardScope := []
  relations : RelationalGuards.State := {}

instance : CoeFun RecordScope (fun _ => String → Name → Estimate) := ⟨fun records root field => records.interval root [field]⟩

def updateRecord (records : RecordScope) (name : String) (fields : Name → Estimate)
    (facts : Name → Option (String × Evidence) := fun _ => none)
    (literals : List Name → Option Result := fun _ => none)
    (paths : List Name → Estimate := fun _ => .unknown) : RecordScope :=
  { interval := fun root path =>
      if root = name then
        match path with
        | [field] => fields field
        | _ => paths path
      else records.interval root path
    evidence := fun root field => if root = name then facts field else records.evidence root field
    literals := fun root parts => if root = name then literals parts else records.literals root parts
    guards := records.guards.filter (fun binding => binding.1 != name)
    relations := RelationalGuards.forget records.relations name }

def emptyRecords : RecordScope := { interval := fun _ _ => .unknown }

/-- Each known field belongs to the visible binding of its record. -/
def RecordModels (records : RecordScope) (env : Env) : Prop :=
  ∀ root path b, records.interval root path = .known b →
    ∃ r x, env.lookup root = some r ∧ r.project path = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi

theorem emptyRecords_sound (env : Env) : RecordModels emptyRecords env := by
  intro root field b h
  contradiction

/-- A projection reads a field by its text. -/
theorem Result.project_text {r : Result} {a b : Name} (same : a.text = b.text) :
    r.project [a] = r.project [b] := by
  cases r <;> simp [Result.project, same]

/-- The known fields of records, as field ranges for estimates. -/
def recordFields (records : RecordScope) : FieldScope := fun root path =>
  match records.interval root (path.map fun part => ⟨part, ⟨0, 0⟩⟩) with
  | .known b => some b
  | _ => none

theorem recordFields_sound {records : RecordScope} {env : Env} (h : RecordModels records env) :
    FieldModels (recordFields records) env := by
  intro root path b known
  unfold recordFields at known
  split at known <;> try contradiction
  rename_i bound found
  cases known
  obtain ⟨r, x, lookup, projected, lo, hi⟩ := h root _ _ found
  exact ⟨r, x, lookup, fun parts same => (projectNames (b := path.map fun part => ⟨part, ⟨0, 0⟩⟩) (by simp [same, Function.comp_def])).trans projected,
    lo, hi⟩

def refineRecordBranch (file : File) (records : RecordScope) (ty : String) (op : Op) (taken : Bool)
    (left right : Value) : RecordScope :=
  let refined := refineTypedBranchFields file records.guards (recordFields records) ty op taken left right
  { records with
    interval := fun root path =>
      match refined root (path.map Name.text) with
      | some b => .known b
      | none => records.interval root path
    relations := RelationalGuards.refine file records.guards records.relations ty op taken left right }

theorem refineRecordBranch_sound {file : File} {records : RecordScope} {env : Env}
    {op : Op} {taken withMatch : Bool} {left right : Value} {type : String} {a b : Result}
    (models : RecordModels records env) (seed : GuardModels records.guards env)
    (first : SourceEvaluates file withMatch env left type a)
    (second : SourceEvaluates file withMatch env right type b) (decision : op.test a b = taken) :
    RecordModels (refineRecordBranch file records type op taken left right) env := by
  have refined := refineTypedBranchFields_sound (recordFields_sound models) seed first second decision
  intro root path b known
  unfold refineRecordBranch at known
  dsimp only at known
  split at known
  · rename_i bound found
    cases known
    obtain ⟨record, x, lookup, projected, lo, hi⟩ := refined _ _ _ found
    exact ⟨record, x, lookup, projected _ rfl, lo, hi⟩
  · exact models _ _ _ known

/-- What a function knows of its parameters' fields, as known record fields. -/
def paramRecords (file : File) (f : FnDecl) : RecordScope :=
  { interval := fun root field =>
      match paramFields file f root (field.map Name.text) with
      | some b => .known b
      | none => .unknown }

theorem paramRecords_sound {file : File} {f : FnDecl} {env : Env} (h : FieldArgsAdmitted file f env) :
    RecordModels (paramRecords file f) env := by
  intro root field b known
  change (match paramFields file f root (field.map Name.text) with
    | some bound => Estimate.known bound
    | none => Estimate.unknown) = .known b at known
  split at known <;> try contradiction
  rename_i bound found
  cases known
  obtain ⟨record, x, lookup, projected, lo, hi⟩ := paramFields_sound h root _ _ found
  exact ⟨record, x, lookup, projected field rfl, lo, hi⟩

theorem RecordModels.bind {records : RecordScope} {env : Env} {name : String}
    {fields : Name → Estimate} {facts : Name → Option (String × Evidence)}
    {literals : List Name → Option Result} {paths : List Name → Estimate} {r : Result} (hs : RecordModels records env)
    (bound : ∀ field b, fields field = .known b →
      ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi)
    (nested : ∀ path b, paths path = .known b →
      ∃ x, r.project path = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi) :
    RecordModels (updateRecord records name fields facts literals paths) ((name, r) :: env) := by
  intro root field b known
  by_cases same : root = name
  · subst root
    have projected : ∃ x, r.project field = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
      cases field with
      | nil => exact nested [] b (by simpa [updateRecord] using known)
      | cons first rest =>
        cases rest with
        | nil => exact bound first b (by simpa [updateRecord] using known)
        | cons => exact nested _ b (by simpa [updateRecord] using known)
    obtain ⟨x, found, lo, hi⟩ := projected
    exact ⟨r, x, by simp, found, lo, hi⟩
  · obtain ⟨old, x, found, projected, lo, hi⟩ := hs root field b
      (by simpa [updateRecord, same] using known)
    have different : (root == name) = false := by simpa using same
    exact ⟨old, x, by simpa only [List.lookup_cons, different] using found, projected, lo, hi⟩

private def literalFieldEstimate (file : File) (s : Scope) (ty : String) (field : Name) :
    Value → Estimate
  | .parts fields _ =>
    match fieldInitializer field.text fields (file.partTypes ty) with
    | some (fieldType, value) => estimateCall file s fieldType value
    | none => .unknown
  | _ => .unknown

private theorem literalFieldEstimate_sound {file : File} {s : Scope} {env : Env} {ty : String}
    {field : Name} {v : Value} {b : Bounds} {r : Result} {withMatch : Bool}
    (known : literalFieldEstimate file s ty field v = .known b) (hs : Models s env)
    (ev : SourceEvaluates file withMatch env v ty r) :
    ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
  cases v <;> try simp [literalFieldEstimate] at known
  case parts fields pos =>
    split at known <;> try contradiction
    rename_i fty fv selected
    cases ev with
    | parts eval =>
      obtain ⟨value, lookup, computed⟩ := fieldInitializer_sound selected eval
      obtain ⟨x, rfl, lo, hi⟩ := estimateCall_sound hs _ known computed
      exact ⟨x, by simp [Result.project, lookup], lo, hi⟩

def receiverFieldEstimate (file : File) (s : Scope) (records : RecordScope) (ty : String) (field : Name) :
    Value → Estimate
  | .path name parts =>
    if parts.isEmpty && (choiceOf? file ty name.text).isNone then
      if (s.lookup name.text).isSome then records name.text field else
      match file.values.find? (·.name.text == name.text) with
      | some v => literalFieldEstimate file [] v.type.text field v.value
      | none => .unknown
    else .unknown
  | .parts fields pos => literalFieldEstimate file s ty field (.parts fields pos)
  | _ => .unknown

theorem receiverFieldEstimate_sound {file : File} {s : Scope} {env : Env} {ty : String}
    {records : RecordScope} {field : Name} {v : Value} {b : Bounds} {r : Result} {withMatch : Bool}
    (known : receiverFieldEstimate file s records ty field v = .known b) (hs : Models s env)
    (hr : RecordModels records env)
    (ev : SourceEvaluates file withMatch env v ty r) :
    ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
  cases v <;> try simp only [receiverFieldEstimate, reduceCtorEq] at known
  case parts => exact literalFieldEstimate_sound (by simpa only [receiverFieldEstimate] using known) hs ev
  case path head parts =>
    cases parts with
    | cons p ps => simp [receiverFieldEstimate, literalFieldEstimate] at known
    | nil =>
      simp only [List.isEmpty_nil, Bool.true_and] at known
      split at known <;> try contradiction
      rename_i clear
      have noTag : choiceOf? file ty head.text = none := by simpa using clear
      split at known
      · obtain ⟨record, x, bound, projected, lo, hi⟩ := hr head.text [field] b known
        cases ev with
        | tagAlone tag => rw [noTag] at tag; contradiction
        | value _ absent _ _ _ _ => rw [bound] at absent; contradiction
        | param _ found path _ =>
          rw [bound] at found
          cases found
          simp only [Result.project, Option.some.injEq] at path
          cases path
          exact ⟨x, projected, lo, hi⟩
      rename_i notLocal
      have noLocal : s.lookup head.text = none := by
        cases h : s.lookup head.text with
        | none => rfl
        | some _ => simp only [h, Option.isSome_some, not_true_eq_false] at notLocal
      have noBinding : env.lookup head.text = none := by simpa [noLocal] using hs head.text
      split at known <;> try contradiction
      rename_i global selected
      cases ev with
      | tagAlone tag => rw [noTag] at tag; contradiction
      | param _ found _ _ => rw [noBinding] at found; contradiction
      | value _ _ found evaluated projected _ =>
        rw [selected] at found
        cases found
        simp only [Result.project, Option.some.injEq] at projected
        cases projected
        exact literalFieldEstimate_sound known empty_models evaluated

private def methodFieldBounds (file : File) (s : Scope) (records : RecordScope)
    (receiver : String) (target arg : Value) (f : FnDecl) (p q : ParamDecl)
    (field : Name) (c : Predicate) : Option Bounds := do
  let some (out, input) := c.fields | none
  let some root := c.parameter | none
  let some (.parameter addend) := c.addend | none
  if out.text != field.text || root.text != p.name.text || addend.text != q.name.text ||
      p.name.text == q.name.text then none else do
    let a := FieldAddend.parameter q.name
    let (ty, _) ← postFieldAddition file f c out input a
    let .known left := receiverFieldEstimate file s records receiver input target | none
    let .known right := estimateCall file s q.type.text arg | none
    let sum : Bounds := ⟨left.lo + right.lo, left.hi + right.hi⟩
    let usableAddend := (checkedFieldAddition file f c out input a).isSome || decide (0 ≤ right.lo)
    if sumFits file ty sum && (fieldAdditionCheck file f c out input a).error?.isNone &&
        usableAddend && f.pre.all (fun pre =>
          if pre.sumField.isSome then matchesSumRequirement p.name input a pre && sum.evidence.proves pre
          else pre.subject.text == q.name.text && right.evidence.proves pre)
      then some sum else none

private def recordPathEstimate (file : File) (s : Scope) (records : RecordScope)
    (ty : String) (path : List Name) (v : Value) : Estimate :=
  match v with
  | .path root leading =>
    if leading.isEmpty && (choiceOf? file ty root.text).isSome then .unknown
    else records.interval root.text (leading ++ path)
  | _ => literalPathEstimate file s path ty v

private theorem recordPathEstimate_sound {file : File} {s : Scope} {records : RecordScope} {env : Env}
    {ty : String} {path : List Name} {v : Value} {b : Bounds} {r : Result} {withMatch : Bool}
    (known : recordPathEstimate file s records ty path v = .known b)
    (hs : Models s env) (hr : RecordModels records env) (ev : SourceEvaluates file withMatch env v ty r) :
    ∃ x, r.project path = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
  cases v <;> try exact literalPathEstimate_sound hs (by simpa only [recordPathEstimate] using known) ev
  case path root leading =>
    simp only [recordPathEstimate] at known
    split at known <;> try contradiction
    rename_i noTag
    obtain ⟨record, x, lookup, projected, lo, hi⟩ := hr root.text _ b known
    cases ev with
    | tagAlone tag => simp [tag] at noTag
    | value _ absent _ _ _ => simp [absent] at lookup
    | param _ found projection _ =>
      rw [lookup] at found
      cases found
      rw [projectAppend path projection] at projected
      exact ⟨x, projected, lo, hi⟩

private def parameterFieldEstimate (file : File) (s : Scope) (records : RecordScope)
    (ty : String) (field : Name) (rest : List Name) (v : Value) : Estimate :=
  if rest.isEmpty then fieldWithType file ty field v (receiverFieldEstimate file s records ty field v)
  else recordPathEstimate file s records ty (field :: rest) v

private theorem parameterFieldEstimate_sound {file : File} {s : Scope} {records : RecordScope} {env : Env}
    {ty : String} {field : Name} {rest : List Name} {v : Value} {b : Bounds} {r : Result} {withMatch : Bool}
    (known : parameterFieldEstimate file s records ty field rest v = .known b)
    (hs : Models s env) (hr : RecordModels records env) (ev : SourceEvaluates file withMatch env v ty r) :
    ∃ x, r.project (field :: rest) = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
  cases rest with
  | nil =>
    exact fieldWithType_sound (fun _ known => receiverFieldEstimate_sound known hs hr ev) ev known
  | cons => exact recordPathEstimate_sound known hs hr ev

/-- Whether an argument meets what the callee requires of its parameter: an integer
argument's known range meets each requirement on it, and a record argument's known
field ranges meet each requirement on its fields. -/
private abbrev ParameterFieldEstimate := String → Name → List Name → Value → Estimate

private def paramArgMeets (file : File) (s : Scope) (records : RecordScope) (fieldEstimate : ParameterFieldEstimate)
    (g : FnDecl)
    (p : ParamDecl) (v : Value) : Bool :=
  (!intBacked file p.type.text ||
    match estimateCallIn file s (recordFields records) p.type.text v with
    | .known b =>
      decide (integerMin (file.integerStorage p.type.text) ≤ b.lo ∧ b.hi ≤ integerMax (file.integerStorage p.type.text)) &&
        withinType file p.type.text b && (paramPre g p).all b.evidence.proves
    | _ => false) &&
  g.pre.all fun c =>
    if c.subject.text == p.name.text then
      match c.field with
      | none => true
      | some field =>
        match requirementFieldType file g.params c with
        | none => false
        | some ty =>
          match fieldEstimate p.type.text field c.fieldTail v with
          | .known b =>
            decide (integerMin (file.integerStorage ty) ≤ b.lo ∧ b.hi ≤ integerMax (file.integerStorage ty)) &&
              withinType file ty b && (fieldPre g p.name.text ((field :: c.fieldTail).map Name.text)).all b.evidence.proves
          | _ => false
    else true

private def argsMeetWith (file : File) (s : Scope) (records : RecordScope) (fieldEstimate : ParameterFieldEstimate) (g : FnDecl) :
    List ParamDecl → List Value → Bool
  | [], [] => true
  | p :: ps, v :: vs => paramArgMeets file s records fieldEstimate g p v && argsMeetWith file s records fieldEstimate g ps vs
  | _, _ => false

/-- What admitted arguments give the callee's field requirements, for the parameters `ps`. -/
private def FieldsMet (file : File) (g : FnDecl) (ps : List ParamDecl) (rs : List Result) : Prop :=
  ∀ root field c rest ty, fieldPre g root field = c :: rest → requirementFieldType file g.params c = some ty →
    ps.any (·.name.text == root) = true →
    ∃ record x, (bindParams ps rs).lookup root = some record ∧
      (∀ parts : List Name, parts.map Name.text = field → record.project parts = some (.number x)) ∧
      Admitted (file.integerStorage ty) (fieldPre g root field) x ∧ InTypeRange file ty x

private theorem argsMeetWith_sound {file : File} {s : Scope} {records : RecordScope} {g : FnDecl}
    {env : Env} {withMatch : Bool} {fieldEstimate : ParameterFieldEstimate}
    (hs : Models s env) (hr : RecordModels records env)
    (fieldSound : ∀ {ty field parts v b r}, fieldEstimate ty field parts v = .known b →
      SourceEvaluates file withMatch env v ty r →
      ∃ x, r.project (field :: parts) = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi) :
    ∀ {ps : List ParamDecl} {vs : List Value} {rs : List Result},
      argsMeetWith file s records fieldEstimate g ps vs = true →
      SourceEvaluatesArgs file withMatch env vs (ps.map (·.type.text)) rs →
      ArgsAdmitted file g ps rs ∧ FieldsMet file g ps rs
  | [], [], [], _, _ => ⟨trivial, fun _ _ _ _ _ _ _ none => by simp at none⟩
  | p :: ps, v :: vs, r :: rs, ok, .cons ev rest => by
    simp only [argsMeetWith, Bool.and_eq_true] at ok
    obtain ⟨meets, restOk⟩ := ok
    unfold paramArgMeets at meets
    simp only [Bool.and_eq_true] at meets
    obtain ⟨intOk, fieldsOk⟩ := meets
    obtain ⟨admitted, met⟩ := argsMeetWith_sound hs hr fieldSound restOk rest
    refine ⟨⟨?_, admitted⟩, ?_⟩
    · intro numeric
      simp only [numeric, Bool.not_true, Bool.false_or] at intOk
      split at intOk <;> try contradiction
      rename_i b known
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at intOk
      obtain ⟨⟨⟨lo, hi⟩, inType⟩, proves⟩ := intOk
      obtain ⟨x, rfl, loX, hiX⟩ := estimateCallIn_sound hs (recordFields_sound hr) v known ev
      exact ⟨x, rfl, ⟨by omega, by omega, fun c hc => Evidence.proves_sound (proves c hc)
        (Bounds.evidence_contains loX hiX)⟩, withinType_sound inType loX hiX⟩
    · intro root field c tail ty selected typed named
      by_cases here : p.name.text = root
      · subst here
        have member : c ∈ fieldPre g p.name.text field := by rw [selected]; simp
        obtain ⟨inPre, picked⟩ := List.mem_filter.mp member
        simp only [Bool.and_eq_true, beq_iff_eq] at picked
        obtain ⟨⟨subject, _⟩, onField⟩ := picked
        cases hf : c.field with
        | none => simp [hf] at onField
        | some written =>
          have pathEq : (written :: c.fieldTail).map Name.text = field := by simpa [hf] using onField
          have check := List.all_eq_true.mp fieldsOk c inPre
          simp only [subject, beq_self_eq_true, ↓reduceIte, hf, typed] at check
          split at check <;> try contradiction
          rename_i b known
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at check
          obtain ⟨⟨⟨lo, hi⟩, inType⟩, proves⟩ := check
          obtain ⟨x, projected, loX, hiX⟩ := fieldSound known ev
          refine ⟨r, x, by simp [bindParams], fun parts same => ?_, ⟨by omega, by omega, ?_⟩,
            withinType_sound inType loX hiX⟩
          · rw [projectNames (same.trans pathEq.symm)]
            exact projected
          · intro d hd
            rw [← pathEq] at hd
            exact Evidence.proves_sound (proves d hd) (Bounds.evidence_contains loX hiX)
      · have later : ps.any (·.name.text == root) = true := by
          simp only [List.any_cons, Bool.or_eq_true, beq_iff_eq] at named
          rcases named with same | rest
          · exact absurd same here
          · exact rest
        obtain ⟨record, x, found, projected, admits, inRange⟩ := met root field c tail ty selected typed later
        have different : (root == p.name.text) = false :=
          beq_eq_false_iff_ne.mpr fun same => here same.symm
        exact ⟨record, x, by simpa only [bindParams, List.lookup_cons, different] using found,
          projected, admits, inRange⟩
  | [], _ :: _, _, ok, _ => by simp [argsMeetWith] at ok
  | _ :: _, [], _, ok, _ => by simp [argsMeetWith] at ok
  | [], [], _ :: _, _, ev => by cases ev
  | _ :: _, _ :: _, [], _, ev => by cases ev

private def argsMeet (file : File) (s : Scope) (records : RecordScope) (g : FnDecl) :
    List ParamDecl → List Value → Bool :=
  argsMeetWith file s records (parameterFieldEstimate file s records) g

private theorem argsMeet_sound {file : File} {s : Scope} {records : RecordScope} {g : FnDecl}
    {env : Env} {withMatch : Bool} (hs : Models s env) (hr : RecordModels records env)
    {ps : List ParamDecl} {vs : List Value} {rs : List Result}
    (ok : argsMeet file s records g ps vs = true)
    (ev : SourceEvaluatesArgs file withMatch env vs (ps.map (·.type.text)) rs) :
    ArgsAdmitted file g ps rs ∧ FieldsMet file g ps rs :=
  argsMeetWith_sound hs hr (fun known evaluated => parameterFieldEstimate_sound known hs hr evaluated) ok ev

/-- A requirement's field belongs to one of the function's parameters. -/
private theorem fieldArgs_of_met {file : File} {g : FnDecl} {rs : List Result}
    (met : FieldsMet file g g.params rs) : FieldArgsAdmitted file g (bindParams g.params rs) := by
  intro root field c tail ty selected typed
  apply met root field c tail ty selected typed
  have member : c ∈ fieldPre g root field := by rw [selected]; simp
  obtain ⟨_, picked⟩ := List.mem_filter.mp member
  simp only [Bool.and_eq_true, beq_iff_eq] at picked
  unfold requirementFieldType at typed
  cases hp : g.params.find? (·.name.text == c.subject.text) with
  | none => simp [hp] at typed
  | some q =>
    have named := List.find?_some hp
    simp only [beq_iff_eq] at named
    exact List.any_eq_true.mpr ⟨q, List.mem_of_find?_eq_some hp, by simp [named, picked.1.1]⟩

/-- A field of a callee's result, when every argument meets its requirements. -/
private def callFieldEstimate (file : File) (s : Scope) (records : RecordScope) (field : Name)
    (g : FnDecl) (args : List Value) : Estimate :=
  if usesFieldRanges file g && argsMeet file s records g g.params args then
    resultFieldBody file g.result.text field g.returnValue (paramFields file g) (contractScope file g) g.steps
  else .unknown

private theorem callFieldEstimate_sound {file : File} {s : Scope} {records : RecordScope} {env : Env}
    {field : Name} {g : FnDecl} {args : List Value} {actual : List Result} {b : Bounds}
    {r : Result} {withMatch : Bool}
    (known : callFieldEstimate file s records field g args = .known b)
    (hs : Models s env) (hr : RecordModels records env)
    (argsEv : SourceEvaluatesArgs file withMatch env args (g.params.map (·.type.text)) actual)
    (body : SourceEvaluatesBody file withMatch (bindParams g.params actual)
      g.steps g.returnValue g.result.text r) :
    ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
  unfold callFieldEstimate at known
  split at known <;> try contradiction
  rename_i accepted
  simp only [Bool.and_eq_true] at accepted
  obtain ⟨admitted, met⟩ := argsMeet_sound hs hr accepted.2 argsEv
  exact resultFieldBody_sound (contractScope_sound admitted) (paramFields_sound (fieldArgs_of_met met)) known body

private def methodSumEstimate (file : File) (s : Scope) (records : RecordScope) (field : Name)
    (f : FnDecl) (receiver : String) (target : Value) : List Value → Estimate
  | [arg] =>
    match f.params with
    | [p, q] =>
      ((f.post.findSome? (methodFieldBounds file s records receiver target arg f p q field)).map
        Estimate.known).getD .unknown
    | _ => .unknown
  | _ => .unknown

private def initializerFieldEstimate (file : File) (s : Scope) (records : RecordScope) (ty : String)
    (field : Name) : Value → Estimate
  | .method target fn args receiver =>
    match file.fnNamed? (methodKey receiver fn.text) with
    | some f =>
      if usesFieldRanges file f then
        if f.params.head?.any (·.type.text == receiver) then
          callFieldEstimate file s records field f (target :: args)
        else .unknown
      else methodSumEstimate file s records field f receiver target args
    | none => .unknown
  | .call name args =>
    match file.fnNamed? name.text with
    | some f => callFieldEstimate file s records field f args
    | none => .unknown
  | v@(.parts ..) | v@(.ifValue ..) => resultField file s (recordFields records) ty field v
  | v => receiverFieldEstimate file s records ty field v

private theorem methodFieldBounds_sound {file : File} {s : Scope} {records : RecordScope} {env : Env}
    {receiver : String} {target arg : Value} {f : FnDecl} {p q : ParamDecl} {field : Name} {c : Predicate}
    {bounds : Bounds} {record argument returned : Result} {withMatch : Bool}
    (known : methodFieldBounds file s records receiver target arg f p q field c = some bounds)
    (hs : Models s env) (hr : RecordModels records env)
    (left : SourceEvaluates file withMatch env target receiver record)
    (right : SourceEvaluates file withMatch env arg q.type.text argument)
    (body : SourceEvaluatesBody file withMatch [(p.name.text, record), (q.name.text, argument)]
      f.steps f.returnValue f.result.text returned) :
    ∃ x, returned.project [field] = some (.number x) ∧ bounds.lo ≤ x ∧ x ≤ bounds.hi := by
  cases fields : c.fields with
  | none => simp [methodFieldBounds, fields] at known
  | some pair =>
    obtain ⟨out, input⟩ := pair
    cases param : c.parameter with
    | none => simp [methodFieldBounds, fields, param] at known
    | some root =>
      cases addend : c.addend with
      | none => simp [methodFieldBounds, fields, param, addend] at known
      | some value =>
        cases value with
        | literal => simp [methodFieldBounds, fields, param, addend] at known
        | parameter name =>
          simp only [methodFieldBounds, fields, param, addend] at known
          split at known <;> try contradiction
          rename_i invalid
          have ⟨⟨⟨outMatches, rootMatches⟩, _⟩, distinct⟩ :
              ((out.text = field.text ∧ root.text = p.name.text) ∧ name.text = q.name.text) ∧
                p.name.text ≠ q.name.text := by
            simpa only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, not_or, Decidable.not_not] using invalid
          cases selected : postFieldAddition file f c out input (.parameter q.name) with
          | none => simp [selected, Bind.bind, Option.bind] at known
          | some pair =>
            obtain ⟨ty, op⟩ := pair
            simp only [selected, Bind.bind, Option.bind] at known
            split at known <;> try contradiction
            rename_i lb hl
            split at known <;> try contradiction
            rename_i rb hh
            split at known <;> try contradiction
            rename_i allowed
            cases known
            obtain ⟨x, hx, lx, ux⟩ := receiverFieldEstimate_sound hl hs hr left
            obtain ⟨y, rfl, ly, uy⟩ := estimateCall_sound hs _ hh right
            have lower := Int.add_le_add lx ly
            have upper := Int.add_le_add ux uy
            simp only [Bool.and_eq_true, sumFits, decide_eq_true_eq] at allowed
            have different : (q.name.text == p.name.text) = false := by simpa using Ne.symm distinct
            have nonnegative (direct : checkedFieldAddition file f c out input (.parameter q.name) = none) :
                0 ≤ y := by
              have bound : 0 ≤ rb.lo := by simpa [direct] using allowed.1.2
              exact Int.le_trans bound ly
            have output := postFieldAddition_exact selected param body
              (by simp [rootMatches]) hx (by simp [addendValue, List.lookup_cons, different])
              (fun direct _ => nonnegative direct)
              (Int.le_trans allowed.1.1.1.1 lower) (Int.le_trans upper allowed.1.1.1.2)
            refine ⟨x + y, ?_, lower, upper⟩
            cases returned <;> simpa [Result.project, outMatches] using output

private theorem initializerFieldEstimate_sound {file : File} {s : Scope} {records : RecordScope}
    {env : Env} {ty : String} {field : Name} {v : Value} {b : Bounds} {r : Result} {withMatch : Bool}
    (known : initializerFieldEstimate file s records ty field v = .known b)
    (hs : Models s env) (hr : RecordModels records env)
    (ev : SourceEvaluates file withMatch env v ty r) :
    ∃ x, r.project [field] = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
  cases v <;> try exact receiverFieldEstimate_sound (by simpa only [initializerFieldEstimate] using known) hs hr ev
  case ifValue => exact resultField_sound hs (recordFields_sound hr) known ev
  case parts =>
    exact resultField_sound hs (recordFields_sound hr) (by simpa only [initializerFieldEstimate] using known) ev
  case call name args =>
    cases ev with
    | call found argsEv body =>
      exact callFieldEstimate_sound (by simpa only [initializerFieldEstimate, found] using known) hs hr argsEv body
  case method target fn args receiver =>
    cases ev with
    | @method _ _ _ _ _ _ callee _ _ _ found nonempty targetEv argsEv body =>
      simp only [initializerFieldEstimate, found] at known
      split at known
      · split at known <;> try contradiction
        rename_i acceptsReceiver
        apply callFieldEstimate_sound known hs hr _ body
        cases params : callee.params with
        | nil => exact False.elim (nonempty params)
        | cons p rest =>
          have same : p.type.text = receiver := by simpa [params] using acceptsReceiver
          exact .cons (by simpa only [same] using targetEv) (by simpa [params] using argsEv)
      · cases args with
        | nil => simp [methodSumEstimate] at known
        | cons arg tail =>
          cases tail with
          | cons arg2 rest => simp [methodSumEstimate] at known
          | nil =>
            simp only [methodSumEstimate] at known
            split at known <;> try contradiction
            rename_i p q params
            generalize result :
              List.findSome? (methodFieldBounds file s records receiver target arg callee p q field)
                callee.post = value at known
            cases value with
            | none => simp at known
            | some bounds =>
              simp at known
              subst bounds
              obtain ⟨clause, _, selected⟩ := List.exists_of_findSome?_eq_some result
              rw [params] at argsEv body
              cases argsEv with
              | cons argEv restEv =>
                cases restEv with
                | nil =>
                  exact methodFieldBounds_sound selected hs hr targetEv argEv
                    (by simpa [bindParams] using body)

/-- One-sided facts can be used when the evaluated record has its declared shape. -/
def RecordEvidenceModels (file : File) (records : RecordScope) (env : Env) : Prop :=
  ∀ root field ty e, records.evidence root field = some (ty, e) →
    ∃ record, env.lookup root = some record ∧ (FieldResultKnown file record ty field →
      ∃ x, record.project [field] = some (.number x) ∧ e.contains x)

/-- Keep the bounds of a binding when its value can be estimated safely. -/
def bindLocal (file : File) (s : Scope) (n t : Name) (v : Value) : Scope :=
  (n.text, match estimateCall file s t.text v with
    | .known b => some b
    | _ => none) :: s

/-- Evaluation of a binding preserves the correspondence of the two scopes. -/
theorem bindLocal_sound {withMatch : Bool} {file : File} {s : Scope} {env : Env} {n t : Name}
    {v : Value} {r : Result} (hs : Models s env) (he : SourceEvaluates file withMatch env v t.text r) :
    Models (bindLocal file s n t v) ((n.text, r) :: env) :=
  hs.bind n.text (by
    intro b hb
    split at hb <;> try contradiction
    cases hb
    exact estimateCall_sound hs v (by assumption) he)

/-- Each candidate describes all results for the inputs admitted by the callee. -/
def FieldSummarySound (file : File) (summary : FnDecl → Name → Option Evidence) : Prop :=
  ListOK file ∧ ∀ {f field e args r withMatch}, summary f field = some e →
    FieldResultKnown file r f.result.text field →
    ArgsAdmitted file f f.params args →
    FieldArgsAdmitted file f (bindParams f.params args) →
    SourceEvaluatesBody file withMatch (bindParams f.params args) f.steps f.returnValue f.result.text r →
    ∃ x, r.project [field] = some (.number x) ∧ e.contains x

/-- When an argument already carries a checked field guarantee, try deriving the
result again without assuming that requirement. Other requirements stay visible. -/
private def independentlyCheckedFields (file : File) (records : RecordScope) (g : FnDecl)
    (args : List Value) : FnDecl :=
  { g with pre := g.pre.filter fun c => ! ((do
      let field ← c.field
      let (p, v) ← (g.params.zip args).find? fun (p, _) => p.name.text == c.subject.text
      let .path root [] := v | none
      let (ty, evidence) ← records.evidence root.text field
      if ty == p.type.text && (choiceOf? file ty root.text).isNone then some (evidence.proves c)
      else none : Option Bool).getD false) }

private def tightenFieldBounds (b : Bounds) (e : Evidence) : Bounds :=
  ⟨max b.lo (e.lo.getD b.lo), min b.hi (e.hi.getD b.hi)⟩

private theorem tightenFieldBounds_sound {b : Bounds} {e : Evidence} {x : Int}
    (lo : b.lo ≤ x) (hi : x ≤ b.hi) (known : e.contains x) :
    (tightenFieldBounds b e).lo ≤ x ∧ x ≤ (tightenFieldBounds b e).hi := by
  obtain ⟨lower, upper, _⟩ := known
  have lowerBound : e.lo.getD b.lo ≤ x := by cases value : e.lo <;> simp_all
  have upperBound : x ≤ e.hi.getD b.hi := by cases value : e.hi <;> simp_all
  simp only [tightenFieldBounds]
  omega

private def recordedParameterBound (file : File) (records : RecordScope) (ty : String)
    (field : Name) : List Name → Value → Option Evidence
  | [], .path root [] => do
    let (source, e) ← records.evidence root.text field
    if source == ty && (choiceOf? file ty root.text).isNone then some e else none
  | _, _ => none

private theorem recordedParameterBound_sound {file : File} {records : RecordScope}
    {env : Env} {ty : String} {field : Name} {rest : List Name} {v : Value} {r : Result}
    {x : Int} {e : Evidence} {withMatch : Bool}
    (facts : RecordEvidenceModels file records env)
    (known : recordedParameterBound file records ty field rest v = some e)
    (ev : SourceEvaluates file withMatch env v ty r)
    (projected : r.project (field :: rest) = some (.number x)) : e.contains x := by
  cases rest <;> try contradiction
  cases v <;> try contradiction
  case path root parts =>
    cases parts <;> try contradiction
    cases stored : records.evidence root.text field with
    | none => simp [recordedParameterBound, stored, Bind.bind, Option.bind] at known
    | some pair =>
      obtain ⟨source, candidate⟩ := pair
      by_cases sameType : source = ty ∧ choiceOf? file ty root.text = none
      · simp [recordedParameterBound, stored, Bind.bind, Option.bind, sameType] at known
        subst candidate
        obtain ⟨record, lookup, contains⟩ := facts root.text field source e stored
        have same := evaluatedBoundName sameType.2 lookup ev
        cases same
        obtain ⟨y, hy, bound⟩ := contains (.inr ⟨x, projected⟩)
        have equal := Option.some.inj (projected.symm.trans hy)
        cases equal
        exact bound
      · simp [recordedParameterBound, stored, Bind.bind, Option.bind, sameType] at known

private def refinedParameterEstimate (file : File) (s : Scope) (records : RecordScope)
    (ty : String) (field : Name) (rest : List Name) (v : Value) : Estimate :=
  match parameterFieldEstimate file s records ty field rest v with
  | .known b => .known ((recordedParameterBound file records ty field rest v).elim b (tightenFieldBounds b))
  | other => other

private theorem refinedParameterEstimate_sound {file : File} {s : Scope} {records : RecordScope}
    {env : Env} {withMatch : Bool} (hs : Models s env) (hr : RecordModels records env)
    (facts : RecordEvidenceModels file records env) {ty field rest v b r}
    (known : refinedParameterEstimate file s records ty field rest v = .known b)
    (ev : SourceEvaluates file withMatch env v ty r) :
    ∃ x, r.project (field :: rest) = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
  cases base : parameterFieldEstimate file s records ty field rest v with
  | unknown | overflow => simp [refinedParameterEstimate, base] at known
  | known full =>
    obtain ⟨x, projected, lo, hi⟩ := parameterFieldEstimate_sound base hs hr ev
    cases refined : recordedParameterBound file records ty field rest v with
    | none =>
      simp [refinedParameterEstimate, base, refined] at known
      subst full
      exact ⟨x, projected, lo, hi⟩
    | some bound =>
      simp [refinedParameterEstimate, base, refined] at known
      subst b
      have contains := recordedParameterBound_sound facts refined ev projected
      exact ⟨x, projected, tightenFieldBounds_sound lo hi contains⟩

private def fieldEvidenceUnderRequirements (summary : FnDecl → Name → Option Evidence) (file : File)
    (scope : Scope) (records : RecordScope) (ty : String) (field : Name) (g : FnDecl)
    (args : List Value) : Option Evidence :=
  if g.result.text == ty && argsMeetWith file scope records (refinedParameterEstimate file scope records) g g.params args then
    (summary g field).filter fun e =>
      g.post.any (fun c => c.field.map (·.text) == some field.text && e.proves c)
  else none

private theorem fieldEvidenceUnderRequirements_sound {summary : FnDecl → Name → Option Evidence} {file : File}
    {scope : Scope} {records : RecordScope} {env : Env} {ty : String} {field : Name}
    {g : FnDecl} {args : List Value} {actual : List Result} {r : Result} {e : Evidence} {withMatch : Bool}
    (sound : FieldSummarySound file summary) (hs : Models scope env) (hr : RecordModels records env)
    (facts : RecordEvidenceModels file records env)
    (known : fieldEvidenceUnderRequirements summary file scope records ty field g args = some e)
    (argsEv : SourceEvaluatesArgs file withMatch env args (g.params.map (·.type.text)) actual)
    (body : SourceEvaluatesBody file withMatch (bindParams g.params actual)
      g.steps g.returnValue g.result.text r) (shape : FieldResultKnown file r ty field) :
    ∃ x, r.project [field] = some (.number x) ∧ e.contains x := by
  unfold fieldEvidenceUnderRequirements at known
  split at known <;> try contradiction
  rename_i checked
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  have candidate : summary g field = some e := by
    cases option : summary g field with
    | none => simp [option] at known
    | some evd =>
      simp [option, Option.filter] at known
      exact congrArg some known.2
  have ⟨admitted, met⟩ := argsMeetWith_sound hs hr (refinedParameterEstimate_sound hs hr facts) checked.2 argsEv
  exact sound.2 candidate (by simpa [checked.1] using shape) admitted (fieldArgs_of_met met) body

private def callFieldEvidenceWith (file : File) (callee : FnDecl → List Value → Option Evidence) : Value → Option Evidence
  | .call fn args =>
    match file.fnNamed? fn.text with
    | some g => callee g args
    | none => none
  | .method target fn args receiver =>
    match file.fnNamed? (methodKey receiver fn.text) with
    | some g =>
      match g.params with
      | p :: _ =>
        if p.type.text == receiver then
          callee g (target :: args)
        else none
      | [] => none
    | none => none
  | _ => none

private theorem callFieldEvidenceWith_sound {file : File} {callee : FnDecl → List Value → Option Evidence} {env : Env} {ty : String} {field : Name}
    {v : Value} {r : Result} {e : Evidence} {withMatch : Bool}
    (calleeSound : ∀ {g args actual}, callee g args = some e →
      SourceEvaluatesArgs file withMatch env args (g.params.map (·.type.text)) actual →
      SourceEvaluatesBody file withMatch (bindParams g.params actual)
        g.steps g.returnValue g.result.text r →
      FieldResultKnown file r ty field →
      ∃ x, r.project [field] = some (.number x) ∧ e.contains x)
    (known : callFieldEvidenceWith file callee v = some e)
    (ev : SourceEvaluates file withMatch env v ty r) (shape : FieldResultKnown file r ty field) :
    ∃ x, r.project [field] = some (.number x) ∧ e.contains x := by
  cases v <;> try simp only [callFieldEvidenceWith, reduceCtorEq] at known
  case call fn args =>
    cases ev with
    | call found argsEv body =>
      exact calleeSound
        (by simpa only [callFieldEvidenceWith, found] using known) argsEv body shape
  case method target fn args receiver =>
    cases ev with
    | @method _ _ _ _ _ _ g _ _ _ found nonempty targetEv argsEv body =>
      cases params : g.params with
      | nil => exact False.elim (nonempty params)
      | cons p rest =>
        simp only [callFieldEvidenceWith, found, params] at known
        split at known <;> try contradiction
        rename_i same
        have receiverType : p.type.text = receiver := beq_iff_eq.mp same
        apply calleeSound known _ body shape
        rw [params]
        exact .cons (by simpa only [receiverType] using targetEv) (by simpa [params] using argsEv)

private def subtractEvidence (e : Evidence) (amount : Int) : Evidence :=
  ⟨e.lo.map (· - amount), e.hi.map (· - amount), e.excluded.map (· - amount)⟩

private theorem subtractEvidence_sound {e : Evidence} {x amount : Int} (known : e.contains x) :
    (subtractEvidence e amount).contains (x - amount) := by
  rcases e with ⟨lo, hi, excluded⟩
  cases lo <;> cases hi <;> cases excluded <;>
    simp [subtractEvidence, Evidence.contains] at known ⊢ <;> omega

private def safeFieldShift (e : Evidence) (wide : Bool) (amount : Int) : Bool :=
  amount == 0 ||
    (decide (0 < amount) && e.lo.any (fun lo => integerMin (if wide then "long" else "int") ≤ lo)) ||
    (decide (amount < 0) && e.hi.any (fun hi => hi ≤ integerMax (if wide then "long" else "int")))

private def calleeFieldSubtraction (file : File) (f : FnDecl) (field root : Name) : Option Int :=
  if returnsInput file f field root field then some 0
  else fieldSubtraction file f field.text root.text field.text

private def fieldShift (narrow wide : Option Int) : Option (Bool × Int) :=
  match narrow with
  | some amount => some (false, amount)
  | none => wide.map (true, ·)

private def calleeFieldShift (file : File) (f : FnDecl) (field root : Name) : Option (Bool × Int) :=
  fieldShift (calleeFieldSubtraction file f field root)
    (longFieldShift file f field.text root.text field.text)

private theorem longShift_exact {e : Evidence} {x amount : Int}
    (fits : InSignedLong x)
    (safe : safeFieldShift e true amount = true)
    (known : e.contains (x - amount)) :
    wrapInteger true (x - amount) = x - amount := by
  simp only [safeFieldShift, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, integerMin, integerMax, ite_true, beq_self_eq_true] at safe
  apply int64_represents_long
  obtain ⟨minInput, maxInput⟩ := fits
  rcases safe with (zero | ⟨positive, lower⟩) | ⟨negative, upper⟩
  · simpa [zero] using (show InSignedLong x from ⟨minInput, maxInput⟩)
  · refine ⟨?_, by omega⟩
    cases lo : e.lo with
    | none => simp [lo] at lower
    | some n => exact Int.le_trans (by simpa [lo] using lower) (known.1 n lo)
  · refine ⟨by omega, ?_⟩
    cases hi : e.hi with
    | none => simp [hi] at upper
    | some n => exact Int.le_trans (known.2.1 n hi) (by simpa [hi] using upper)

private def initializerFieldEvidenceWith (file : File) (callee : FnDecl → List Value → Option Evidence)
    (records : RecordScope) (ty : String) (field : Name) : Value → Option Evidence
  | .path root [] =>
    if (choiceOf? file ty root.text).isNone then do
      let (source, evidence) ← records.evidence root.text field
      if source == ty then some evidence else none
    else none
  | v => callFieldEvidenceWith file callee v

private theorem initializerFieldEvidenceWith_sound {file : File} {callee : FnDecl → List Value → Option Evidence} {records : RecordScope} {env : Env} {ty : String} {field : Name}
    {v : Value} {r : Result} {e : Evidence} {withMatch : Bool}
    (calleeSound : ∀ {g args actual}, callee g args = some e →
      SourceEvaluatesArgs file withMatch env args (g.params.map (·.type.text)) actual →
      SourceEvaluatesBody file withMatch (bindParams g.params actual)
        g.steps g.returnValue g.result.text r →
      FieldResultKnown file r ty field →
      ∃ x, r.project [field] = some (.number x) ∧ e.contains x)
    (facts : RecordEvidenceModels file records env)
    (known : initializerFieldEvidenceWith file callee records ty field v = some e)
    (ev : SourceEvaluates file withMatch env v ty r) (shape : FieldResultKnown file r ty field) :
    ∃ x, r.project [field] = some (.number x) ∧ e.contains x := by
  cases v <;> try simp [initializerFieldEvidenceWith, callFieldEvidenceWith] at known
  case call fn args =>
    exact callFieldEvidenceWith_sound (v := .call fn args)
      calleeSound (by simpa [callFieldEvidenceWith] using known) ev shape
  case method target fn args receiver =>
    exact callFieldEvidenceWith_sound (v := .method target fn args receiver)
      calleeSound (by simpa [callFieldEvidenceWith] using known) ev shape
  case path root parts =>
    cases parts with
    | cons => simp [initializerFieldEvidenceWith, callFieldEvidenceWith] at known
    | nil =>
      simp only [initializerFieldEvidenceWith] at known
      split at known <;> try contradiction
      rename_i noTag
      obtain ⟨⟨source, bound⟩, found, checked⟩ := Option.bind_eq_some_iff.mp known
      split at checked <;> try contradiction
      rename_i sameType
      simp only [Option.some.injEq] at checked
      subst bound
      obtain ⟨record, lookup, holds⟩ := facts root.text field source e found
      have same := evaluatedBoundName noTag lookup ev
      cases same
      exact holds (by simpa [show source = ty from sameType] using shape)

private def transformedCalleeFieldEvidence (file : File)
    (receiver : String → Value → Option Evidence) (ty : String) (field : Name)
    (g : FnDecl) (args : List Value) : Option Evidence := do
  let [p] := g.params | none
  let [arg] := args | none
  if g.result.text == ty && (followParts file ty [field]).any (intBacked file) then do
    let proof ← receiver p.type.text arg
    let (wide, amount) ← calleeFieldShift file g field p.name
    let shifted := subtractEvidence proof amount
    if safeFieldShift shifted wide amount &&
        g.post.any (fun c => c.field.map (·.text) == some field.text && shifted.proves c) then
      some shifted
    else none
  else none

private theorem transformedCalleeFieldEvidence_sound
    {file : File} {receiver : String → Value → Option Evidence} {env : Env}
    {ty : String} {field : Name} {g : FnDecl} {args : List Value} {actual : List Result}
    {r : Result} {e : Evidence} {withMatch : Bool}
    (listOK : ListOK file) (receiverSound : ∀ {type v result e}, receiver type v = some e →
      SourceEvaluates file withMatch env v type result → FieldResultKnown file result type field →
      ∃ x, result.project [field] = some (.number x) ∧ e.contains x)
    (known : transformedCalleeFieldEvidence file receiver ty field g args = some e)
    (argsEv : SourceEvaluatesArgs file withMatch env args (g.params.map (·.type.text)) actual)
    (body : SourceEvaluatesBody file withMatch (bindParams g.params actual)
      g.steps g.returnValue g.result.text r) (shape : FieldResultKnown file r ty field) :
    ∃ x, r.project [field] = some (.number x) ∧ e.contains x := by
  unfold transformedCalleeFieldEvidence at known
  split at known <;> try contradiction
  rename_i p params
  split at known <;> try contradiction
  split at known <;> try contradiction
  rename_i checked
  simp only [Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨proof, bound, known⟩ := Option.bind_eq_some_iff.mp known
  obtain ⟨⟨wide, amount⟩, decreased, known⟩ := Option.bind_eq_some_iff.mp known
  dsimp only at known
  split at known <;> try contradiction
  rename_i safe
  simp only [Bool.and_eq_true] at safe
  simp only [Option.some.injEq] at known
  subst e
  rw [params] at argsEv
  cases actual with
  | nil => cases argsEv
  | cons record tail =>
    cases argsEv with
    | cons first rest =>
      cases rest
      have paramLookup : (bindParams g.params [record]).lookup p.name.text = some record := by
        simp [params, bindParams]
      have shiftedContains (y : Int) (incoming : record.project [field] = some (.number y)) :
          (subtractEvidence proof amount).contains (y - amount) := by
        obtain ⟨z, read, contains⟩ := receiverSound bound first (.inr ⟨y, incoming⟩)
        rw [incoming] at read
        cases read
        exact subtractEvidence_sound contains
      unfold calleeFieldShift fieldShift at decreased
      split at decreased
      · rename_i delta narrow
        cases decreased
        have output : ∃ x, r.project [field] = some (.number x) := by
          rcases shape with whole | numeric
          · cases tyFound : followParts file ty [field] with
            | none => simp [tyFound] at checked
            | some fieldType =>
              have numeric : intBacked file fieldType = true := by simpa [tyFound] using checked.2
              obtain ⟨value, projected, typed⟩ := project_shape file listOK [field] r ty fieldType whole tyFound
              obtain ⟨x, rfl⟩ := integerShape numeric typed
              exact ⟨x, projected⟩
          · exact numeric
        obtain ⟨x, projected⟩ := output
        unfold calleeFieldSubtraction at narrow
        split at narrow
        · rename_i identity
          cases narrow
          have ⟨same, _⟩ := returnsInput_value identity body paramLookup
          exact ⟨x, projected, by simpa using shiftedContains x (same ▸ projected)⟩
        · obtain ⟨value, transformed, incoming⟩ :=
            fieldSubtraction_sound (out := field) (input := field) narrow body paramLookup
          rw [projected] at transformed
          cases value <;> simp [subtractFieldValue] at transformed
          exact ⟨x, projected, transformed.symm ▸ shiftedContains _ incoming⟩
      · obtain ⟨delta, long, paired⟩ := Option.map_eq_some_iff.mp decreased
        cases paired
        obtain ⟨y, incoming, fits, projected⟩ :=
          longFieldShift_sound (out := field) (input := field) long body paramLookup
        have contains := shiftedContains y incoming
        rw [longShift_exact fits safe.1 contains] at projected
        exact ⟨_, projected, contains⟩

private def calleeFieldEvidence (summary : FnDecl → Name → Option Evidence) (file : File)
    (scope : Scope) (records : RecordScope) (receiver : String → Value → Option Evidence)
    (ty : String) (field : Name) (g : FnDecl) (args : List Value) : Option Evidence :=
  (fieldEvidenceUnderRequirements summary file scope records ty field g args).orElse fun _ =>
    (transformedCalleeFieldEvidence file receiver ty field g args).orElse fun _ =>
      if argsMeet file scope records g g.params args then none else
        fieldEvidenceUnderRequirements summary file scope records ty field
          (independentlyCheckedFields file records g args) args

private theorem calleeFieldEvidence_sound {summary : FnDecl → Name → Option Evidence} {file : File}
    {scope : Scope} {records : RecordScope} {env : Env} {receiver : String → Value → Option Evidence} {ty : String} {field : Name}
    {g : FnDecl} {args : List Value} {actual : List Result} {r : Result} {e : Evidence} {withMatch : Bool}
    (sound : FieldSummarySound file summary) (hs : Models scope env) (hr : RecordModels records env)
    (facts : RecordEvidenceModels file records env)
    (receiverSound : ∀ {type v result e}, receiver type v = some e →
      SourceEvaluates file withMatch env v type result → FieldResultKnown file result type field →
      ∃ x, result.project [field] = some (.number x) ∧ e.contains x)
    (known : calleeFieldEvidence summary file scope records receiver ty field g args = some e)
    (argsEv : SourceEvaluatesArgs file withMatch env args (g.params.map (·.type.text)) actual)
    (body : SourceEvaluatesBody file withMatch (bindParams g.params actual)
      g.steps g.returnValue g.result.text r) (shape : FieldResultKnown file r ty field) :
    ∃ x, r.project [field] = some (.number x) ∧ e.contains x := by
  cases base : fieldEvidenceUnderRequirements summary file scope records ty field g args with
  | some fact =>
    simp [calleeFieldEvidence, base] at known
    subst fact
    exact fieldEvidenceUnderRequirements_sound sound hs hr facts base argsEv body shape
  | none =>
    cases copy : transformedCalleeFieldEvidence file receiver ty field g args with
    | some fact =>
      simp [calleeFieldEvidence, base, copy] at known
      subst fact
      exact transformedCalleeFieldEvidence_sound sound.1 receiverSound copy argsEv body shape
    | none =>
      simp only [calleeFieldEvidence, base, copy, Option.orElse_none] at known
      split at known <;> try contradiction
      exact fieldEvidenceUnderRequirements_sound sound hs hr facts known argsEv body shape

/-- The fuel bounds descent through receiver expressions. Each recursive use
inspects a receiver or argument strictly inside the current call. -/
private def initializerFieldEvidenceAt (summary : FnDecl → Name → Option Evidence) (file : File)
    (scope : Scope) (records : RecordScope) (field : Name) : Nat → String → Value → Option Evidence
  | 0, _, _ => none
  | fuel + 1, ty, v =>
    initializerFieldEvidenceWith file
      (calleeFieldEvidence summary file scope records (initializerFieldEvidenceAt summary file scope records field fuel) ty field)
      records ty field v

private theorem initializerFieldEvidenceAt_sound {summary : FnDecl → Name → Option Evidence} {file : File}
    {scope : Scope} {records : RecordScope} {env : Env} {field : Name} {withMatch : Bool}
    (sound : FieldSummarySound file summary) (hs : Models scope env) (hr : RecordModels records env)
    (facts : RecordEvidenceModels file records env) :
    ∀ fuel {ty v r e}, initializerFieldEvidenceAt summary file scope records field fuel ty v = some e →
      SourceEvaluates file withMatch env v ty r → FieldResultKnown file r ty field →
      ∃ x, r.project [field] = some (.number x) ∧ e.contains x
  | 0, _, _, _, _, known, _, _ => by contradiction
  | fuel + 1, _, _, _, _, known, ev, shape =>
    initializerFieldEvidenceWith_sound
      (calleeFieldEvidence_sound sound hs hr facts (initializerFieldEvidenceAt_sound sound hs hr facts fuel))
      facts known ev shape

private def receiverDepth : Value → Nat
  | .method target .. => receiverDepth target + 1
  | .call _ [argument] => receiverDepth argument + 1
  | _ => 1

private def initializerFieldEvidence (summary : FnDecl → Name → Option Evidence) (file : File)
    (scope : Scope) (records : RecordScope) (ty : String) (field : Name) (v : Value) : Option Evidence :=
  initializerFieldEvidenceAt summary file scope records field (receiverDepth v) ty v

private theorem initializerFieldEvidence_sound {summary : FnDecl → Name → Option Evidence} {file : File}
    {scope : Scope} {records : RecordScope} {env : Env} {ty : String} {field : Name}
    {v : Value} {r : Result} {e : Evidence} {withMatch : Bool}
    (sound : FieldSummarySound file summary) (hs : Models scope env) (hr : RecordModels records env)
    (facts : RecordEvidenceModels file records env)
    (known : initializerFieldEvidence summary file scope records ty field v = some e)
    (ev : SourceEvaluates file withMatch env v ty r) (shape : FieldResultKnown file r ty field) :
    ∃ x, r.project [field] = some (.number x) ∧ e.contains x :=
  initializerFieldEvidenceAt_sound sound hs hr facts (receiverDepth v) known ev shape

private def bindRecordWith (summary : FnDecl → Name → Option Evidence) (file : File) (scope : Scope) (records : RecordScope) (n t : Name) (v : Value) :
    RecordScope :=
  updateRecord records n.text
    (fun field => match initializerFieldEstimate file scope records t.text field v with
      | .known b => .known b
      | _ => .unknown)
    (fun field => (initializerFieldEvidence summary file scope records t.text field v).map (t.text, ·))
    (fun parts => literalRecordValue file records.literals parts t.text v)
    (fun parts => recordPathEstimate file scope records t.text parts v)

theorem bindRecordWithLiterals_sound {withMatch : Bool} {summary : FnDecl → Name → Option Evidence}
    {file : File} {scope : Scope} {records : RecordScope} {env : Env} {n t : Name} {v : Value} {r : Result}
    (model : LiteralFieldsModel records.literals env)
    (ev : SourceEvaluates file withMatch env v t.text r) :
    LiteralFieldsModel (bindRecordWith summary file scope records n t v).literals ((n.text, r) :: env) := by
  intro root parts value known
  by_cases same : root = n.text
  · subst root
    exact ⟨r, by simp, literalRecordValue_sound model (by simpa [bindRecordWith, updateRecord] using known) ev⟩
  · obtain ⟨old, lookup, projected⟩ := model root parts value
      (by simpa [bindRecordWith, updateRecord, same] using known)
    have different : (root == n.text) = false := beq_eq_false_iff_ne.mpr same
    exact ⟨old, by simpa only [List.lookup_cons, different] using lookup, projected⟩

/-- A local record bound describes the initializer evaluated in the original scope. -/
private theorem bindRecordWith_sound {withMatch : Bool} {summary : FnDecl → Name → Option Evidence} {file : File} {scope : Scope} {records : RecordScope}
    {env : Env} {n t : Name} {v : Value} {r : Result} (hs : Models scope env)
    (hr : RecordModels records env) (he : SourceEvaluates file withMatch env v t.text r) :
    RecordModels (bindRecordWith summary file scope records n t v) ((n.text, r) :: env) := by
  apply hr.bind
  · intro field b known
    split at known <;> try contradiction
    rename_i bounds estimated
    cases known
    exact initializerFieldEstimate_sound estimated hs hr he
  · intro path b known
    exact recordPathEstimate_sound known hs hr he

private theorem bindRecordWithEvidence_sound {withMatch : Bool} {summary : FnDecl → Name → Option Evidence} {file : File} {scope : Scope} {records : RecordScope}
    {env : Env} {n t : Name} {v : Value} {r : Result} (sound : FieldSummarySound file summary)
    (hs : Models scope env) (hr : RecordModels records env) (facts : RecordEvidenceModels file records env)
    (ev : SourceEvaluates file withMatch env v t.text r) :
    RecordEvidenceModels file (bindRecordWith summary file scope records n t v) ((n.text, r) :: env) := by
  intro root field ty e known
  by_cases same : root = n.text
  · subst root
    simp only [bindRecordWith, updateRecord, if_pos rfl] at known
    cases evidence : initializerFieldEvidence summary file scope records t.text field v with
    | none => simp [evidence] at known
    | some fact =>
      simp [evidence] at known
      obtain ⟨rfl, rfl⟩ := known
      exact ⟨r, by simp, initializerFieldEvidence_sound sound hs hr facts evidence ev⟩
  · have kept : records.evidence root field = some (ty, e) := by
      simpa [bindRecordWith, updateRecord, same] using known
    obtain ⟨record, bound, contains⟩ := facts root field ty e kept
    have different : (root == n.text) = false := by simpa using same
    exact ⟨record, by simpa only [List.lookup_cons, different] using bound, contains⟩

/-- A return can use the field facts gathered as each binding is evaluated. -/
private def returnedLocalEvidence (summary : FnDecl → Name → Option Evidence)
    (branch : Scope → RecordScope → Value → Option Evidence) (file : File) (ty : String) (field : Name) (ret : Value) :
    Scope → RecordScope → List Step → Option Evidence
  | s, records, [] =>
    (initializerFieldEvidence summary file s records ty field ret).orElse fun _ =>
      match initializerFieldEstimate file s records ty field ret with
      | .known b => some b.evidence
      | _ => branch s records ret
  | s, records, .bind n t v :: rest =>
    returnedLocalEvidence summary branch file ty field ret (bindLocal file s n t v) (bindRecordWith summary file s records n t v) rest
  | _, _, _ => none

private theorem returnedLocalEvidence_sound {summary : FnDecl → Name → Option Evidence} {file : File} {ty : String} {field : Name} {ret : Value}
    {branch : Scope → RecordScope → Value → Option Evidence}
    {e : Evidence} {r : Result} {withMatch : Bool} (sound : FieldSummarySound file summary) (shape : FieldResultKnown file r ty field)
    (branchSound : ∀ {s records env v e}, Models s env → RecordModels records env →
      RecordEvidenceModels file records env → branch s records v = some e →
      SourceEvaluates file withMatch env v ty r →
      ∃ x, r.project [field] = some (.number x) ∧ e.contains x) :
    ∀ {s : Scope} {records : RecordScope} {env : Env} {steps : List Step},
      Models s env → RecordModels records env → RecordEvidenceModels file records env →
      returnedLocalEvidence summary branch file ty field ret s records steps = some e →
      SourceEvaluatesBody file withMatch env steps ret ty r →
      ∃ x, r.project [field] = some (.number x) ∧ e.contains x
  | s, records, _, [], hs, hr, facts, known, .ret ev => by
    cases candidate : initializerFieldEvidence summary file s records ty field ret with
    | some fact =>
      simp [returnedLocalEvidence, candidate] at known
      subst fact
      exact initializerFieldEvidence_sound sound hs hr facts candidate ev shape
    | none =>
      cases estimated : initializerFieldEstimate file s records ty field ret with
      | unknown | overflow =>
        exact branchSound hs hr facts (by simpa [returnedLocalEvidence, candidate, estimated] using known) ev
      | known b =>
        simp [returnedLocalEvidence, candidate, estimated] at known
        subst e
        obtain ⟨x, projected, lo, hi⟩ := initializerFieldEstimate_sound estimated hs hr ev
        exact ⟨x, projected, Bounds.evidence_contains lo hi⟩
  | _, _, _, .bind _ _ _ :: _, hs, hr, facts, known, .bind value body =>
    returnedLocalEvidence_sound sound shape branchSound (bindLocal_sound hs value) (bindRecordWith_sound hs hr value)
      (bindRecordWithEvidence_sound sound hs hr facts value) known body
  | _, _, _, .call .. :: _, _, _, _, known, _ => by simp [returnedLocalEvidence] at known
  | _, _, _, .ask .. :: _, _, _, _, known, _ => by simp [returnedLocalEvidence] at known

/-- Keep both bounds only when every alternative has the corresponding bound. -/
private def coverField (a b : Evidence) : Evidence :=
  ⟨a.lo.bind (fun x => b.lo.map (min x)), a.hi.bind (fun x => b.hi.map (max x)), none⟩

private theorem coverField_sound {a b : Evidence} {x : Int}
    (holds : a.contains x ∨ b.contains x) : (coverField a b).contains x := by
  rcases a with ⟨alo, ahi, ae⟩
  rcases b with ⟨blo, bhi, be⟩
  cases alo <;> cases ahi <;> cases blo <;> cases bhi <;>
    simp [coverField, Evidence.contains] at holds ⊢ <;> grind

private def coverFieldArms : List (Option Evidence) → Option Evidence
  | [] => none
  | [arm] => arm
  | a :: b :: rest =>
    (a.bind fun x => (coverFieldArms (b :: rest)).map (coverField x))

private theorem coverFieldArms_sound {arms : List (Option Evidence)} {selected : Option Evidence}
    {e : Evidence} (bound : coverFieldArms arms = some e) (mem : selected ∈ arms) :
    ∃ b, selected = some b ∧ ∀ x, b.contains x → e.contains x := by
  induction arms generalizing e with
  | nil => simp at mem
  | cons a tail ih =>
    cases tail with
    | nil =>
      have same : selected = a := by simpa using mem
      exact ⟨e, by simpa [coverFieldArms, same] using bound, fun _ holds => holds⟩
    | cons b rest =>
      cases ha : a with
      | none => simp [coverFieldArms, ha] at bound
      | some first =>
        cases hb : coverFieldArms (b :: rest) with
        | none => simp [coverFieldArms, ha, hb] at bound
        | some remaining =>
          simp [coverFieldArms, ha, hb] at bound
          subst e
          rcases List.mem_cons.mp mem with same | other
          · exact ⟨first, same.trans ha, fun _ holds => coverField_sound (.inl holds)⟩
          · obtain ⟨b, found, covers⟩ := ih hb other
            exact ⟨b, found, fun _ holds => coverField_sound (.inr (covers _ holds))⟩

private def branchFieldEvidence (summary : FnDecl → Name → Option Evidence) (file : File)
    (ty : String) (field : Name) : Nat → Scope → RecordScope → Value → Option Evidence
  | 0, _, _, _ => none
  | fuel + 1, s, records, ret =>
    let arm := fun steps ret => returnedLocalEvidence summary
      (branchFieldEvidence summary file ty field fuel) file ty field ret s records (steps.getD [])
    match ret with
    | .ifValue _ _ _ _ yes no _ =>
      coverFieldArms [arm yes.steps yes.result, arm no.steps no.result]
    | .matchValue _ _ arms _ => coverFieldArms (arms.map fun a => arm a.steps a.result)
    | _ => none

private theorem branchFieldEvidence_sound {summary : FnDecl → Name → Option Evidence} {file : File}
    {ty : String} {field : Name} {r : Result} {withMatch : Bool}
    (sound : FieldSummarySound file summary) (shape : FieldResultKnown file r ty field) :
    ∀ fuel {s : Scope} {records : RecordScope} {env : Env} {ret : Value} {e : Evidence},
      Models s env → RecordModels records env → RecordEvidenceModels file records env →
      branchFieldEvidence summary file ty field fuel s records ret = some e →
      SourceEvaluates file withMatch env ret ty r →
      ∃ x, r.project [field] = some (.number x) ∧ e.contains x
  | 0, _, _, _, _, _, _, _, _, known, _ => by simp [branchFieldEvidence] at known
  | fuel + 1, s, records, env, ret, e, hs, hr, facts, known, ev => by
    let arm := fun (steps : Option (List Step)) ret =>
      returnedLocalEvidence summary (branchFieldEvidence summary file ty field fuel)
        file ty field ret s records (steps.getD [])
    have armSound (steps : Option (List Step)) (value : Value) (arms : List (Option Evidence))
        (bound : coverFieldArms arms = some e) (mem : arm steps value ∈ arms)
        (body : SourceEvaluatesBody file withMatch env (steps.getD []) value ty r) :
        ∃ x, r.project [field] = some (.number x) ∧ e.contains x := by
      obtain ⟨b, found, covers⟩ := coverFieldArms_sound bound mem
      obtain ⟨x, projected, contains⟩ :=
        returnedLocalEvidence_sound sound shape (branchFieldEvidence_sound sound shape fuel)
          hs hr facts found body
      exact ⟨x, projected, covers x contains⟩
    cases ret <;> try simp only [branchFieldEvidence, reduceCtorEq] at known
    case ifValue op left right operandType yes no pos =>
      cases ev with
      | ifValue _ _ _ body =>
        dsimp only at body
        have bound : coverFieldArms [arm yes.steps yes.result, arm no.steps no.result] = some e := known
        split at body
        · exact armSound _ _ _ bound (by simp) body
        · exact armSound _ _ _ bound (by simp) body
    case matchValue subject parts arms pos =>
      have bound : coverFieldArms (arms.map fun a => arm a.steps a.result) = some e := known
      cases ev with
      | matchLocal _ _ found body =>
        exact armSound _ _ _ bound (List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some found, rfl⟩) body
      | matchGlobal _ _ _ _ found body =>
        exact armSound _ _ _ bound (List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some found, rfl⟩) body

private def returnBranchDepth : Value → Nat
  | .ifValue _ _ _ _ ⟨_, yes⟩ ⟨_, no⟩ _ => max (returnBranchDepth yes) (returnBranchDepth no) + 1
  | .matchValue _ _ arms _ =>
    (arms.attach.map fun ⟨arm, _⟩ => returnBranchDepth arm.result).foldl max 0 + 1
  | _ => 0
termination_by v => sizeOf v
decreasing_by
  all_goals
    simp_wf
    first
    | omega
    | have smaller := List.sizeOf_lt_of_mem ‹_ ∈ _›
      rename_i arm _ _
      cases arm
      simp_all
      omega

private def mergeFieldEvidence : Option Evidence → Option Evidence → Option Evidence
  | some a, some b => some ⟨
    (a.lo.map fun x => max x (b.lo.getD x)).orElse (fun _ => b.lo),
    (a.hi.map fun x => min x (b.hi.getD x)).orElse (fun _ => b.hi),
    a.excluded.orElse (fun _ => b.excluded)⟩
  | none, b => b
  | a, none => a

private theorem mergeFieldEvidence_sound {a b : Option Evidence} {e : Evidence} {x : Int}
    (merged : mergeFieldEvidence a b = some e)
    (left : ∀ h, a = some h → h.contains x)
    (right : ∀ h, b = some h → h.contains x) : e.contains x := by
  cases a with
  | none => exact right e merged
  | some a =>
    cases b with
    | none => exact left e merged
    | some b =>
      cases merged
      obtain ⟨alo, ahi, ane⟩ := left a rfl
      obtain ⟨blo, bhi, bne⟩ := right b rfl
      refine ⟨?_, ?_, ?_⟩
      · cases ha : a.lo <;> cases hb : b.lo <;> simp [mergeFieldEvidence, ha, hb] at alo blo ⊢ <;> omega
      · cases ha : a.hi <;> cases hb : b.hi <;> simp [mergeFieldEvidence, ha, hb] at ahi bhi ⊢ <;> omega
      · cases ha : a.excluded
        · simpa [ha] using bne
        · simpa [ha] using ane

/-- Derive bounds from function bodies along acyclic call chains. Bound the
depth by the number of declarations so summary computation always terminates. -/
private def fieldSummary (file : File) : Nat → FnDecl → Name → Option Evidence
  | 0 => conditionalFieldEvidence file
  | fuel + 1 => fun f field =>
    mergeFieldEvidence (conditionalFieldEvidence file f field)
      (returnedLocalEvidence (fieldSummary file fuel)
        (branchFieldEvidence (fieldSummary file fuel) file f.result.text field
          (returnBranchDepth f.returnValue)) file f.result.text field f.returnValue
        (contractScope file f) (paramRecords file f) f.steps)

private theorem fieldSummary_sound {file : File} (listOK : ListOK file) :
    ∀ fuel, FieldSummarySound file (fieldSummary file fuel)
  | 0 => by
    refine ⟨listOK, ?_⟩
    intro f field e args r withMatch known shape admitted fields ev
    exact conditionalFieldEvidence_sound known listOK (.inr shape) admitted fields ev
  | fuel + 1 => by
    refine ⟨listOK, ?_⟩
    intro f field e args r withMatch known shape admitted fields ev
    have left := fun {bound : Evidence} (candidate : conditionalFieldEvidence file f field = some bound) =>
      conditionalFieldEvidence_sound candidate listOK (.inr shape) admitted fields ev
    let localBound := returnedLocalEvidence (fieldSummary file fuel)
      (branchFieldEvidence (fieldSummary file fuel) file f.result.text field
        (returnBranchDepth f.returnValue)) file f.result.text field f.returnValue
      (contractScope file f) (paramRecords file f) f.steps
    have right := fun {bound : Evidence} (candidate : localBound = some bound) =>
      returnedLocalEvidence_sound (fieldSummary_sound listOK fuel) shape
        (branchFieldEvidence_sound (fieldSummary_sound listOK fuel) shape _)
        (contractScope_sound admitted) (paramRecords_sound fields)
        (by simp [RecordEvidenceModels, paramRecords]) candidate ev
    simp only [fieldSummary] at known
    generalize ha : conditionalFieldEvidence file f field = a at known
    change mergeFieldEvidence a localBound = some e at known
    generalize hb : localBound = b at known
    cases a with
    | none => exact right (hb.trans known)
    | some a =>
      obtain ⟨x, projected, holds⟩ := left ha
      refine ⟨x, projected, mergeFieldEvidence_sound known ?_ ?_⟩
      · intro h same
        cases same
        exact holds
      · intro h same
        obtain ⟨y, read, bound⟩ := right (hb.trans same)
        rw [projected] at read
        cases read
        exact bound

def rangeFieldEvidence (file : File) : FnDecl → Name → Option Evidence :=
  fieldSummary file file.fns.length

theorem rangeFieldEvidence_sound {file : File} (listOK : ListOK file) :
    FieldSummarySound file (rangeFieldEvidence file) :=
  fieldSummary_sound listOK _

private def bindRecord (file : File) : Scope → RecordScope → Name → Name → Value → RecordScope :=
  bindRecordWith (rangeFieldEvidence file) file

/-- Read a local record field using the same checked evidence as a call argument. -/
private def projectedFieldEvidence (file : File) (root field : Name) :
    Scope → RecordScope → List Step → Option (String × Evidence)
  | _, records, [] => records.evidence root.text field
  | s, records, .bind n t v :: rest =>
    projectedFieldEvidence file root field (bindLocal file s n t v) (bindRecord file s records n t v) rest
  | _, _, _ => none

private def valueFieldShift (file : File) (out : String) (root field : Name) (v : Value) :
    Option (Bool × Int) :=
  fieldShift (fieldValueSubtraction file out root.text field.text v)
    (longValueShift file root.text field.text out v)

private theorem valueFieldShift_sound {file : File} {root field : Name} {out : String}
    {e : Evidence} {x amount : Int} {wide withMatch : Bool} {v : Value} {env : Env} {record : Result}
    (checked : valueFieldShift file out root field v = some (wide, amount))
    (safe : safeFieldShift (subtractEvidence e amount) wide amount = true)
    (lookup : env.lookup root.text = some record)
    (holds : ∀ y, record.project [field] = some (.number y) → e.contains y)
    (ev : SourceEvaluates file withMatch env v out (.number x)) :
    (subtractEvidence e amount).contains x := by
  unfold valueFieldShift fieldShift at checked
  split at checked
  · rename_i delta narrow
    cases checked
    obtain ⟨value, projected, equal⟩ := fieldValueSubtraction_sound v narrow ev lookup
    cases value <;> simp [subtractFieldValue] at equal
    rw [equal]
    exact subtractEvidence_sound (holds _ projected)
  · obtain ⟨delta, long, paired⟩ := Option.map_eq_some_iff.mp checked
    cases paired
    obtain ⟨y, projected, fits, equal⟩ := longValueShift_sound lookup long ev
    have contains := subtractEvidence_sound (amount := amount) (holds y projected)
    rw [longShift_exact fits safe contains] at equal
    rw [Result.number.inj equal]
    exact contains

private theorem projectedFieldEvidence_sound {file : File} {root field : Name} {out source : String}
    {e : Evidence} {x amount : Int} {wide withMatch : Bool} {v : Value} (listOK : ListOK file)
    (checked : valueFieldShift file out root field v = some (wide, amount))
    (safe : safeFieldShift (subtractEvidence e amount) wide amount = true) :
    ∀ {s : Scope} {records : RecordScope} {env : Env} {steps : List Step},
      Models s env → RecordModels records env → RecordEvidenceModels file records env →
      projectedFieldEvidence file root field s records steps = some (source, e) →
      SourceEvaluatesBody file withMatch env steps v out (.number x) →
      (subtractEvidence e amount).contains x
  | _, _, _, [], _, _, facts, known, .ret ev => by
    obtain ⟨record, lookup, holds⟩ := facts root.text field source e known
    apply valueFieldShift_sound checked safe lookup _ ev
    intro y projected
    obtain ⟨z, read, contains⟩ := holds (.inr ⟨y, projected⟩)
    rw [projected] at read
    cases read
    exact contains
  | _, _, _, .bind _ _ _ :: _, hs, hr, facts, known, .bind value body =>
    projectedFieldEvidence_sound listOK checked safe (bindLocal_sound hs value) (bindRecordWith_sound hs hr value)
      (bindRecordWithEvidence_sound (rangeFieldEvidence_sound listOK) hs hr facts value) known body
  | _, _, _, .call .. :: _, _, _, _, known, _ => by simp [projectedFieldEvidence] at known
  | _, _, _, .ask .. :: _, _, _, _, known, _ => by simp [projectedFieldEvidence] at known

private def projectionRoot : Value → Option (Name × Name)
  | .path root [field] => some (root, field)
  | .binary _ left (.number ..) => projectionRoot left
  | _ => none

def returnedProjectionEvidence (file : File) (f : FnDecl) : Option Evidence := do
  let (root, field) ← projectionRoot f.returnValue
  let (wide, amount) ← valueFieldShift file f.result.text root field f.returnValue
  let (_, evidence) ← projectedFieldEvidence file root field (unknownParamScope f.params) emptyRecords f.steps
  let shifted := subtractEvidence evidence amount
  if safeFieldShift shifted wide amount then some shifted else none

theorem returnedProjectionEvidence_sound {file : File} {f : FnDecl} {e : Evidence} {args : List Result}
    {x : Int} {withMatch : Bool} (listOK : ListOK file)
    (known : returnedProjectionEvidence file f = some e) (shapes : ShapeArgs file args f.params)
    (ev : SourceEvaluatesBody file withMatch (bindParams f.params args) f.steps f.returnValue f.result.text (.number x)) :
    e.contains x := by
  unfold returnedProjectionEvidence at known
  obtain ⟨⟨root, field⟩, _, known⟩ := Option.bind_eq_some_iff.mp known
  obtain ⟨⟨wide, amount⟩, checked, known⟩ := Option.bind_eq_some_iff.mp known
  obtain ⟨⟨source, bound⟩, found, known⟩ := Option.bind_eq_some_iff.mp known
  dsimp only at known
  split at known <;> try contradiction
  simp only [Option.some.injEq] at known
  subst e
  exact projectedFieldEvidence_sound listOK checked (by assumption) (unknownParamScope_sound shapes) (emptyRecords_sound _)
    (by simp [RecordEvidenceModels, emptyRecords]) found ev

/-- Discard sums and parameter relations that referred to a name before it was rebound. -/
def forgetSumName (name : String) (assumptions : List Predicate) : List Predicate :=
  assumptions.filter fun c =>
    c.subject.text != name && c.parameter.all (·.text != name) &&
      (match c.addend with
       | some (.parameter n) => n.text != name
       | _ => c.parameter.any (·.text != name))

/-- A field sum requirement relates the two visible values. -/
def SumModels (assumptions : List Predicate) (env : Env) : Prop :=
  ∀ c ∈ assumptions, ∀ field arg, c.sumField = some field → c.addend = some (.parameter arg) →
    ∃ record x y, env.lookup c.subject.text = some record ∧
      record.project [field] = some (.number x) ∧ env.lookup arg.text = some (.number y) ∧ Holds c (x + y)

theorem SumModels.bind {assumptions : List Predicate} {env : Env} {name : String} {newValue : Result}
    (model : SumModels assumptions env) :
    SumModels (forgetSumName name assumptions) ((name, newValue) :: env) := by
  intro c member field arg fields addend
  obtain ⟨old, kept⟩ := List.mem_filter.mp member
  have names : (c.subject.text == name) = false ∧ (arg.text == name) = false := by
    simp only [Bool.and_eq_true, addend] at kept
    simpa [bne] using And.intro kept.1.1 kept.2
  obtain ⟨record, x, y, source, projection, argument, holds⟩ := model c old field arg fields addend
  exact ⟨record, x, y, by simpa only [List.lookup_cons, names.1] using source,
    projection, by simpa only [List.lookup_cons, names.2] using argument, holds⟩

structure Obligation where
  fn : String
  pre : Predicate
  scope : Scope
  arg : Value
  type : String
  receiver : Option (Value × String × Name) := none
  records : RecordScope := emptyRecords
  assumptions : List Predicate := []
  /-- A requirement on this field of the argument, `requires square.side >= 0`. -/
  field : Option Name := none

/-- The path of the required number inside the argument. -/
def Obligation.required (o : Obligation) : List Name :=
  match o.field with
  | some field => field :: o.pre.fieldTail
  | none => []

/-- The type checker has already checked the arity and the clause subject. -/
def obligation (file : File) (s : Scope) (records : RecordScope) (assumptions : List Predicate) (key : String) (args : List Value) : List Obligation :=
  match file.fnNamed? key, args with
  | some { pre := clauses, params := ps, .. }, vs =>
    clauses.filterMap fun c =>
      match c.sumField, ps.zip vs with
      | some field, [(receiver, record), (p, v)] =>
        some ⟨key, c, s, v, p.type.text, some (record, receiver.type.text, field), records, assumptions, none⟩
      | _, pairs =>
        (pairs.find? (·.1.name.text == c.subject.text)).map fun (p, v) =>
          ⟨key, c, s, v, p.type.text, none, records, assumptions, c.field⟩
  | _, _ => []

abbrev VisitValue (α : Type) := Scope → RecordScope → List Predicate → Value → List α

abbrev BindingFacts := Scope → RecordScope → List Predicate → Name → Value → List Predicate

structure WalkVisitor (α : Type) where
  onValue : VisitValue α
  onBinding : BindingFacts := fun _ _ _ _ _ => []

/-- Intersect the known ends with one comparison. A number left out moves an end only
when it is that end. -/
private def meet (e : Evidence) : Comparison × Int → Evidence
  | (.gt, n) => { e with lo := some (max (e.lo.getD (n + 1)) (n + 1)) }
  | (.ge, n) => { e with lo := some (max (e.lo.getD n) n) }
  | (.lt, n) => { e with hi := some (min (e.hi.getD (n - 1)) (n - 1)) }
  | (.le, n) => { e with hi := some (min (e.hi.getD n) n) }
  | (.eq, n) => { e with lo := some (max (e.lo.getD n) n), hi := some (min (e.hi.getD n) n) }
  | (.ne, n) =>
    { e with lo := e.lo.map (fun lo => if lo = n then n + 1 else lo)
             hi := e.hi.map (fun hi => if hi = n then n - 1 else hi) }

private theorem meet_contains {e : Evidence} {op : Comparison} {n x : Int} (within : e.contains x)
    (holds : RelationalGuards.compare op x n = true) : (meet e (op, n)).contains x := by
  obtain ⟨lo, hi, excluded⟩ := e
  obtain ⟨above, below, apart⟩ := within
  dsimp only at above below
  cases op <;> refine ⟨?_, ?_, apart⟩ <;> intro limit known <;>
    simp only [RelationalGuards.compare, decide_eq_true_eq] at holds <;>
    cases lo <;> cases hi <;>
    simp [meet] at known above below <;> (try split at known) <;> omega

/-- Intersect with every comparison. Each pass can uncover an end that another
comparison moves, so the order in which they were written does not matter. -/
private def meetAll (limits : List (Comparison × Int)) (e : Evidence) : Evidence :=
  limits.foldl (fun e _ => limits.foldl meet e) e

private theorem meetAll_contains {limits : List (Comparison × Int)} {e : Evidence} {x : Int}
    (within : e.contains x) (holds : ∀ op n, (op, n) ∈ limits → RelationalGuards.compare op x n = true) :
    (meetAll limits e).contains x := by
  have pass : ∀ (ls : List (Comparison × Int)) (e : Evidence),
      (∀ op n, (op, n) ∈ ls → RelationalGuards.compare op x n = true) → e.contains x →
      (ls.foldl meet e).contains x := by
    intro ls
    induction ls with
    | nil => intro e _ within; exact within
    | cons limit rest ih =>
      intro e holds within
      exact ih _ (fun op n member => holds op n (by simp [member]))
        (meet_contains within (holds limit.1 limit.2 (by simp)))
  have passes : ∀ (rounds : List (Comparison × Int)) (e : Evidence), e.contains x →
      (rounds.foldl (fun e _ => limits.foldl meet e) e).contains x := by
    intro rounds
    induction rounds with
    | nil => intro e within; exact within
    | cons _ rest ih => intro e within; exact ih _ (pass limits e holds within)
  exact passes limits e within

/-- The known field ranges, and those that comparisons with literals gave both ends of. -/
private def comparedFields (records : RecordScope) : FieldScope := fun root path =>
  (recordFields records root path).orElse fun _ =>
    let range := meetAll (RelationalGuards.limitsAt records.relations ⟨root, path⟩) { lo := none, hi := none }
    match range.lo, range.hi with
    | some lo, some hi => some ⟨lo, hi⟩
    | _, _ => none

private theorem comparedFields_sound {records : RecordScope} {env : Env} (models : RecordModels records env)
    (limited : RelationalGuards.Limited records.relations env)
    (aliases : RelationalGuards.AliasModels records.relations env) :
    FieldModels (comparedFields records) env := by
  intro root path b known
  cases prior : recordFields records root path with
  | some bounds => exact recordFields_sound models root path b (by simpa [comparedFields, prior] using known)
  | none =>
    simp only [comparedFields, prior, Option.orElse_none] at known
    split at known <;> try contradiction
    rename_i lo hi above below
    cases known
    have present : RelationalGuards.limitsAt records.relations ⟨root, path⟩ ≠ [] := by
      intro none_
      simp [none_, meetAll] at above
    obtain ⟨⟨op, n⟩, member⟩ := List.exists_mem_of_ne_nil _ present
    obtain ⟨x, read, _⟩ := RelationalGuards.limitsAt_sound limited aliases member
    have within := meetAll_contains (e := { lo := none, hi := none }) (x := x) (by simp [Evidence.contains])
      (fun op n member => by
        obtain ⟨y, same, holds⟩ := RelationalGuards.limitsAt_sound limited aliases member
        rw [read] at same
        cases same
        exact holds)
    obtain ⟨record, lookup, projection⟩ := Option.bind_eq_some_iff.mp read
    exact ⟨record, x, lookup, fun parts same =>
      (projectNames (by simp [RelationalGuards.Path.names, same, Function.comp_def])).trans projection,
      within.1 _ above, within.2.1 _ below⟩

/-- Everything known where a value is evaluated holds there. -/
structure KnownAt (scope : Scope) (records : RecordScope) (env : Env) : Prop where
  names : Models scope env
  fields : RecordModels records env
  guards : GuardModels records.guards env
  relations : RelationalGuards.Models records.relations env
  limited : RelationalGuards.Limited records.relations env

theorem KnownAt.refine {file : File} {scope : Scope} {records : RecordScope} {env : Env} {ty : String}
    {op : Op} {taken withMatch : Bool} {left right : Value} {a b : Result} (here : KnownAt scope records env)
    (first : SourceEvaluates file withMatch env left ty a)
    (second : SourceEvaluates file withMatch env right ty b) (decision : op.test a b = taken) :
    KnownAt (refineBranch file scope ty op taken left right) (refineRecordBranch file records ty op taken left right) env :=
  ⟨refineBranch_sound here.names first second decision,
    refineRecordBranch_sound here.fields here.guards first second decision, here.guards,
    RelationalGuards.refine_sound here.relations here.guards first second decision,
    RelationalGuards.refine_limited here.limited here.relations.2 here.guards first second decision⟩

/-- An end that needs both of these. -/
private def bothEnds (f : Int → Int → Int) : Option Int → Option Int → Option Int
  | some x, some y => some (f x y)
  | _, _ => none

private def sumRange (op : Op) (a b : Evidence) : Evidence :=
  if op == .plus then { lo := bothEnds (· + ·) a.lo b.lo, hi := bothEnds (· + ·) a.hi b.hi }
  else { lo := bothEnds (· - ·) a.lo b.hi, hi := bothEnds (· - ·) a.hi b.lo }

/-- Whether a sum or difference must fit its representation. An end that is not known is
still safe when the operation moves away from it: taking a positive number from one that
fits cannot pass the largest. A `long` wraps, so it needs both ends. -/
private def sumSafe (op : Op) (wide : Bool) (a b : Evidence) : Bool :=
  let below := (sumRange op a b).lo.any fun lo => decide ((if wide then longMin else intMin) ≤ lo)
  let above := (sumRange op a b).hi.any fun hi => decide (hi ≤ (if wide then longMax else intMax))
  let falls := if op == .plus then a.hi.any (· ≤ 0) || b.hi.any (· ≤ 0) else b.lo.any (0 ≤ ·)
  let rises := if op == .plus then a.lo.any (0 ≤ ·) || b.lo.any (0 ≤ ·) else b.hi.any (· ≤ 0)
  (below && above) || (!wide && (below || rises) && (above || falls))

/-- What is known of a sum or difference that fits. -/
private def sumEvidence (op : Op) (wide : Bool) (a b : Evidence) : Option Evidence :=
  if sumSafe op wide a b then some (sumRange op a b) else none

private theorem sumEvidence_sound {op : Op} {wide : Bool} {a b e : Evidence} {x y : Int}
    (kind : op = .plus ∨ op = .minus) (known : sumEvidence op wide a b = some e)
    (hx : a.contains x) (hy : b.contains y) : e.contains (op.arithmetic wide x y) := by
  unfold sumEvidence at known
  split at known <;> try contradiction
  rename_i safe
  cases known
  obtain ⟨alo, ahi, _⟩ := a
  obtain ⟨blo, bhi, _⟩ := b
  have hxl := hx.1
  have hxh := hx.2.1
  have hyl := hy.1
  have hyh := hy.2.1
  dsimp only at hxl hxh hyl hyh
  rcases kind with rfl | rfl
  · have same : Op.plus.arithmetic wide x y = x + y := by
      cases wide with
      | false => rfl
      | true =>
        cases alo <;> cases ahi <;> cases blo <;> cases bhi <;>
          simp [sumSafe, sumRange, bothEnds] at safe hxl hxh hyl hyh
        exact wrapInteger_exact true _ (by simp only [↓reduceIte]; omega) (by simp only [↓reduceIte]; omega)
    rw [same]
    cases alo <;> cases ahi <;> cases blo <;> cases bhi <;>
      simp [Evidence.contains, sumRange, bothEnds] at hxl hxh hyl hyh ⊢ <;> omega
  · have same : Op.minus.arithmetic wide x y = x - y := by
      cases wide with
      | false => rfl
      | true =>
        cases alo <;> cases ahi <;> cases blo <;> cases bhi <;>
          simp [sumSafe, sumRange, bothEnds] at safe hxl hxh hyl hyh
        exact wrapInteger_exact true _ (by simp only [↓reduceIte]; omega) (by simp only [↓reduceIte]; omega)
    rw [same]
    cases alo <;> cases ahi <;> cases blo <;> cases bhi <;>
      simp [Evidence.contains, sumRange, bothEnds] at hxl hxh hyl hyh ⊢ <;> omega

private def hullEvidence (a b : Evidence) : Evidence :=
  { lo := bothEnds min a.lo b.lo, hi := bothEnds max a.hi b.hi }

private theorem hullEvidence_contains {a b : Evidence} {x : Int} (either : a.contains x ∨ b.contains x) :
    (hullEvidence a b).contains x := by
  obtain ⟨alo, ahi, _⟩ := a
  obtain ⟨blo, bhi, _⟩ := b
  cases alo <;> cases ahi <;> cases blo <;> cases bhi <;>
    simp [Evidence.contains, hullEvidence, bothEnds] at either ⊢ <;> omega

/-- The range a name or part has before any comparison: a `long` read fits one. -/
private def readRange (file : File) (ty : String) : Evidence :=
  if file.storedPrimitive ty == "long" then { lo := some longMin, hi := some longMax }
  else { lo := none, hi := none }

private theorem readRange_sound {file : File} {ty : String} {env : Env} {head : Name} {parts : List Name}
    {x : Int} {withMatch : Bool} (ev : SourceEvaluates file withMatch env (.path head parts) ty (.number x)) :
    (readRange file ty).contains x := by
  unfold readRange
  split
  · rename_i wide
    have stored : ∃ t rep, file.typeNamed? ty = some t ∧ t.body = .stored rep ∧ rep.text = "long" := by
      unfold File.storedPrimitive at wide
      split at wide <;> simp_all
    obtain ⟨t, rep, declared, representation, long⟩ := stored
    have fits : admitsResult file ty (.number x) = true → InSignedLong x := by
      intro admitted
      simp [admitsResult, declared, representation, storedNumberAdmitted, long] at admitted
      exact admitted.2
    have range : InSignedLong x := by
      cases ev with
      | param _ _ _ admitted => exact fits admitted
      | value _ _ _ _ _ admitted => exact fits admitted
    simpa [Evidence.contains, InSignedLong] using range
  · simp [Evidence.contains]

/-- The known range of a value that has both ends. -/
private def estimatedEvidence (file : File) (scope : Scope) (records : RecordScope) (ty : String) (value : Value) :
    Option Evidence :=
  match estimateCallIn file scope (comparedFields records) ty value with
  | .known b => some b.evidence
  | _ => none

private theorem estimatedEvidence_sound {file : File} {scope : Scope} {records : RecordScope} {env : Env}
    {ty : String} {withMatch : Bool} {value : Value} {e : Evidence} {r : Result} (here : KnownAt scope records env)
    (known : estimatedEvidence file scope records ty value = some e)
    (ev : SourceEvaluates file withMatch env value ty r) : ∃ x, r = .number x ∧ e.contains x := by
  unfold estimatedEvidence at known
  split at known <;> try contradiction
  rename_i b found
  cases known
  obtain ⟨x, same, lo, hi⟩ := estimateCallIn_sound here.names
    (comparedFields_sound here.fields here.limited here.relations.2) value found ev
  exact ⟨x, same, Bounds.evidence_contains lo hi⟩

/-- What comparisons with literals said of a name or part. -/
private def pathLimits (file : File) (records : RecordScope) (ty : String) (root : Name) (parts : List Name) :
    List (Comparison × Int) :=
  if (choiceOf? file ty root.text).isNone then
    RelationalGuards.limitsAt records.relations ⟨root.text, parts.map Name.text⟩
  else []

private theorem pathLimits_sound {file : File} {scope : Scope} {records : RecordScope} {env : Env} {ty : String}
    {withMatch : Bool} {root : Name} {parts : List Name} {r : Result} (here : KnownAt scope records env)
    (ev : SourceEvaluates file withMatch env (.path root parts) ty r) {op : Comparison} {n : Int}
    (member : (op, n) ∈ pathLimits file records ty root parts) :
    ∃ x, r = .number x ∧ RelationalGuards.compare op x n = true := by
  unfold pathLimits at member
  split at member
  · rename_i noChoice
    obtain ⟨x, read, holds⟩ := RelationalGuards.limitsAt_sound here.limited here.relations.2 member
    have same := RelationalGuards.read_evaluated_path (suffix := []) (by simpa using noChoice)
      (by simpa using read) ev
    exact ⟨x, by simpa [Result.project] using same, holds⟩
  · simp at member

/-- What is known of a number, with either end missing: from its estimate, from the
comparisons around it, and through sums and conditionals of such values. -/
def valueEvidence (file : File) (scope : Scope) (records : RecordScope) (ty : String) (value : Value) :
    Option Evidence :=
  let estimate := estimatedEvidence file scope records ty value
  match value with
  | .path root parts =>
    let limits := pathLimits file records ty root parts
    if estimate.isNone && limits.isEmpty then none
    else some (meetAll limits (estimate.getD (readRange file ty)))
  | .binary op left right =>
    estimate.orElse fun _ =>
      if (op.op == .plus || op.op == .minus) && (file.definedOp? ty op.op).isNone then
        (valueEvidence file scope records ty left).bind fun a =>
          (valueEvidence file scope records ty right).bind (sumEvidence op.op (file.isLong ty) a)
      else none
  | .ifValue op left right operandType ⟨yesSteps, yes⟩ ⟨noSteps, no⟩ _ =>
    estimate.orElse fun _ =>
      if (yesSteps.getD []).isEmpty && (noSteps.getD []).isEmpty then
        (valueEvidence file (refineBranch file scope operandType op.op true left right)
            (refineRecordBranch file records operandType op.op true left right) ty yes).bind fun a =>
          (valueEvidence file (refineBranch file scope operandType op.op false left right)
            (refineRecordBranch file records operandType op.op false left right) ty no).map (hullEvidence a)
      else none
  | _ => estimate
termination_by sizeOf value

theorem valueEvidence_sound {file : File} {scope : Scope} {records : RecordScope} {env : Env} {ty : String}
    {withMatch : Bool} (value : Value) {e : Evidence} {r : Result} (here : KnownAt scope records env)
    (known : valueEvidence file scope records ty value = some e)
    (ev : SourceEvaluates file withMatch env value ty r) : ∃ x, r = .number x ∧ e.contains x := by
  have estimated : ∀ e, estimatedEvidence file scope records ty value = some e →
      ∃ x, r = .number x ∧ e.contains x := fun _ found => estimatedEvidence_sound here found ev
  unfold valueEvidence at known
  dsimp only at known
  generalize estimatedEvidence file scope records ty value = estimate at estimated known
  cases shape : value <;> rw [shape] at known ev <;> dsimp only at known
  case path root parts =>
    split at known <;> try contradiction
    rename_i something
    cases known
    have number : ∃ x, r = .number x := by
      cases estimate with
      | some e => exact (estimated e rfl).imp fun _ h => h.1
      | none =>
        obtain ⟨⟨op, n⟩, member⟩ := List.exists_mem_of_ne_nil (pathLimits file records ty root parts)
          (by simpa using something)
        exact (pathLimits_sound here ev member).imp fun _ h => h.1
    obtain ⟨x, rfl⟩ := number
    refine ⟨x, rfl, meetAll_contains ?_ ?_⟩
    · cases estimate with
      | some e =>
        obtain ⟨y, same, within⟩ := estimated e rfl
        cases same
        exact within
      | none => exact readRange_sound ev
    · intro op n member
      obtain ⟨y, same, holds⟩ := pathLimits_sound here ev member
      cases same
      exact holds
  case binary op left right =>
    cases estimate with
    | some e' =>
      simp only [Option.orElse_some, Option.some.injEq] at known
      exact known ▸ estimated e' rfl
    | none =>
      simp only [Option.orElse_none] at known
      split at known <;> try contradiction
      rename_i primitive
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at primitive
      obtain ⟨a, first, known⟩ := Option.bind_eq_some_iff.mp known
      obtain ⟨b, second, known⟩ := Option.bind_eq_some_iff.mp known
      cases ev with
      | defined own _ _ _ => rw [primitive.2] at own; contradiction
      | primitive _ _ evalL evalR | unwrapped _ _ _ _ evalL evalR =>
        obtain ⟨x, sameX, hx⟩ := valueEvidence_sound left here first evalL
        obtain ⟨y, sameY, hy⟩ := valueEvidence_sound right here second evalR
        cases sameX
        cases sameY
        exact ⟨_, rfl, sumEvidence_sound primitive.1 known hx hy⟩
  case ifValue op left right operandType yes no position =>
    obtain ⟨yesSteps, yes⟩ := yes
    obtain ⟨noSteps, no⟩ := no
    dsimp only at known
    cases estimate with
    | some e' =>
      simp only [Option.orElse_some, Option.some.injEq] at known
      exact known ▸ estimated e' rfl
    | none =>
      simp only [Option.orElse_none] at known
      split at known <;> try contradiction
      rename_i plain
      simp only [Bool.and_eq_true, List.isEmpty_iff] at plain
      obtain ⟨a, first, known⟩ := Option.bind_eq_some_iff.mp known
      obtain ⟨b, second, same⟩ := Option.map_eq_some_iff.mp known
      subst same
      cases ev with
      | ifValue _ evalL evalR body =>
        dsimp only at body
        split at body
        · rename_i holds
          dsimp only at body
          rw [plain.1] at body
          cases body with
          | ret result =>
            obtain ⟨x, same, within⟩ := valueEvidence_sound yes (here.refine evalL evalR holds) first result
            exact ⟨x, same, hullEvidence_contains (.inl within)⟩
        · rename_i fails
          dsimp only at body
          rw [plain.2] at body
          cases body with
          | ret result =>
            obtain ⟨x, same, within⟩ :=
              valueEvidence_sound no (here.refine evalL evalR (by simpa using fails)) second result
            exact ⟨x, same, hullEvidence_contains (.inr within)⟩
  all_goals exact estimated e known
termination_by sizeOf value
decreasing_by
  all_goals
    rw [shape]
    simp_wf
    omega

/-- The ends known of a value that has no range, kept under the name it is given. A name
for another name or part shares what is known of that one. -/
private def nameLimits (file : File) (scope : Scope) (records : RecordScope) (n t : Name) (v : Value) :
    List (RelationalGuards.Path × Comparison × Int) :=
  match v, estimateCallIn file scope (comparedFields records) t.text v with
  | .path .., _ | _, .known _ => []
  | _, _ =>
    match valueEvidence file scope records t.text v with
    | some e => (e.lo.toList.map fun lo => (⟨n.text, []⟩, .ge, lo)) ++ e.hi.toList.map fun hi => (⟨n.text, []⟩, .le, hi)
    | none => []

private theorem nameLimits_sound {file : File} {scope : Scope} {records : RecordScope} {env : Env} {n t : Name}
    {v : Value} {r : Result} {withMatch : Bool} (here : KnownAt scope records env)
    (ev : SourceEvaluates file withMatch env v t.text r) {path : RelationalGuards.Path} {op : Comparison} {k : Int}
    (member : (path, op, k) ∈ nameLimits file scope records n t v) :
    ∃ x, path.read ((n.text, r) :: env) = some (.number x) ∧ RelationalGuards.compare op x k = true := by
  unfold nameLimits at member
  split at member
  · simp at member
  · simp at member
  · split at member
    · rename_i e known
      obtain ⟨x, rfl, within⟩ := valueEvidence_sound _ here known ev
      rcases List.mem_append.mp member with low | high
      · obtain ⟨lo, found, same⟩ := List.mem_map.mp low
        cases same
        exact ⟨x, by simp [RelationalGuards.Path.read, RelationalGuards.Path.names, Result.project],
          by simpa [RelationalGuards.compare] using within.1 _ (Option.mem_toList.mp found)⟩
      · obtain ⟨hi, found, same⟩ := List.mem_map.mp high
        cases same
        exact ⟨x, by simp [RelationalGuards.Path.read, RelationalGuards.Path.names, Result.project],
          by simpa [RelationalGuards.compare] using within.2.1 _ (Option.mem_toList.mp found)⟩
    · simp at member

/-- Keep the bounds of a binding, using what is known of the fields its value reads. -/
def bindWalkLocal (file : File) (s : Scope) (records : RecordScope) (n t : Name) (v : Value) : Scope :=
  (n.text, match estimateCallIn file s (comparedFields records) t.text v with
    | .known b => some b
    | _ => none) :: s

theorem bindWalkLocal_sound {file : File} {s : Scope} {records : RecordScope} {env : Env} {n t : Name}
    {v : Value} {r : Result} {withMatch : Bool} (hs : Models s env) (hr : RecordModels records env)
    (limited : RelationalGuards.Limited records.relations env)
    (aliases : RelationalGuards.AliasModels records.relations env)
    (ev : SourceEvaluates file withMatch env v t.text r) :
    Models (bindWalkLocal file s records n t v) ((n.text, r) :: env) :=
  hs.bind n.text (by
    intro b hb
    split at hb <;> try contradiction
    cases hb
    exact estimateCallIn_sound hs (comparedFields_sound hr limited aliases) v (by assumption) ev)

/-- A conditional binding keeps only intervals that cover both returned
records. Its guard can start from the representation of a parameter field. -/
def bindWalkRecord (file : File) (s : Scope) (records : RecordScope)
    (n t : Name) (v : Value) : RecordScope :=
  let relations := RelationalGuards.bindAlias file records.guards records.relations n t v
  let bound := { bindRecord file s records n t v with
    guards := (n.text, t.text) :: records.guards
    relations := { relations with limits := nameLimits file s records n t v ++ relations.limits } }
  if hasLongFieldGuard file v then
    { bound with interval := fun root path =>
        match path with
        | [field] =>
          if root == n.text then
            match resultField file s (recordFields records) t.text field v records.guards with
            | .known b => .known b
            | _ => bound.interval root path
          else bound.interval root path
        | _ => bound.interval root path }
  else bound

theorem bindWalkRecord_sound {file : File} {s : Scope} {records : RecordScope}
    {env : Env} {n t : Name} {v : Value} {r : Result} {withMatch : Bool}
    (hs : Models s env) (hr : RecordModels records env) (seed : GuardModels records.guards env)
    (ev : SourceEvaluates file withMatch env v t.text r) :
    RecordModels (bindWalkRecord file s records n t v) ((n.text, r) :: env) := by
  have standard := bindRecordWith_sound (summary := rangeFieldEvidence file) hs hr (n := n) ev
  intro root path b known
  unfold bindWalkRecord at known
  dsimp only at known
  split at known
  · dsimp only at known
    split at known
    · rename_i field
      split at known
      · rename_i same
        split at known
        · rename_i b' estimated
          cases known
          obtain ⟨x, projected, lo, hi⟩ := resultFieldWithGuards_sound hs (recordFields_sound hr) estimated ev seed
          exact ⟨r, x, by simp [beq_iff_eq.mp same], projected, lo, hi⟩
        · exact standard _ _ _ known
      · exact standard _ _ _ known
    · exact standard _ _ _ known
  · exact standard _ _ _ known

/-- What is known before a binding, and of its value, is known after it. -/
theorem KnownAt.bind {file : File} {s : Scope} {records : RecordScope} {env : Env} {n t : Name} {v : Value}
    {r : Result} {withMatch : Bool} (here : KnownAt s records env)
    (ev : SourceEvaluates file withMatch env v t.text r) :
    KnownAt (bindWalkLocal file s records n t v) (bindWalkRecord file s records n t v) ((n.text, r) :: env) := by
  refine ⟨bindWalkLocal_sound here.names here.fields here.limited here.relations.2 ev,
    bindWalkRecord_sound here.names here.fields here.guards ev, ?_, ?_, ?_⟩
  · unfold bindWalkRecord
    split <;> exact here.guards.bind _ _ _
  · unfold bindWalkRecord
    split <;> exact RelationalGuards.bindAlias_sound here.relations here.guards ev
  · have limits : ∀ path op k, (path, op, k) ∈ nameLimits file s records n t v ++
        (RelationalGuards.bindAlias file records.guards records.relations n t v).limits →
        ∃ x, path.read ((n.text, r) :: env) = some (.number x) ∧ RelationalGuards.compare op x k = true := by
      intro path op k member
      rcases List.mem_append.mp member with added | previous
      · exact nameLimits_sound here ev added
      · exact RelationalGuards.bindAlias_limited here.limited path op k previous
    unfold bindWalkRecord
    split <;> exact limits

/-- Bind a name whose value is not known: a platform's reply, or what a loop gives each
turn. What was known of an earlier value of the name is forgotten, and a comparison can
then say something of this one. -/
def bindUnknown (records : RecordScope) (name type : String) : RecordScope :=
  { updateRecord records name (fun _ => .unknown) with guards := (name, type) :: records.guards }

theorem bindUnknown_sound {records : RecordScope} {env : Env} {name type : String} {r : Result}
    (models : RecordModels records env) (guards : GuardModels records.guards env)
    (relations : RelationalGuards.Models records.relations env)
    (limited : RelationalGuards.Limited records.relations env) :
    RecordModels (bindUnknown records name type) ((name, r) :: env) ∧
      GuardModels (bindUnknown records name type).guards ((name, r) :: env) ∧
      RelationalGuards.Models (bindUnknown records name type).relations ((name, r) :: env) ∧
      RelationalGuards.Limited (bindUnknown records name type).relations ((name, r) :: env) :=
  ⟨RecordModels.bind (fields := fun _ => .unknown) (paths := fun _ => .unknown) (facts := fun _ => none)
      (literals := fun _ => none) models (by simp) (by simp),
    guards.bind _ _ _, RelationalGuards.forget_sound relations, RelationalGuards.forget_limited limited⟩

mutual
/-- Visit the expression itself, then its subexpressions in their own scopes. -/
def walkValue (visit : WalkVisitor α) (file : File) (s : Scope) (records : RecordScope)
    (assumptions : List Predicate) (value : Value) : List α :=
  visit.onValue s records assumptions value ++ match value with
  | .convert _ v => walkValue visit file s records assumptions v
  | .call _ args => walkArguments visit file s records assumptions args
  | .listAppend target item _ _ => walkValue visit file s records assumptions target ++ walkValue visit file s records assumptions item
  | .method v _ args _ =>
    walkValue visit file s records assumptions v ++ walkArguments visit file s records assumptions args
  | .range a b _ => walkValue visit file s records assumptions a ++ walkValue visit file s records assumptions b
  | .binary _ a b => walkValue visit file s records assumptions a ++ walkValue visit file s records assumptions b
  | .tag _ fields | .parts fields _ => walkFields visit file s records assumptions fields
  | .list vs _ => walkArguments visit file s records assumptions vs
  | .matchValue _ _ arms _ => walkArms visit file s records assumptions arms
  | .forValue item collection collectionType accumulator initial body _ =>
    walkValue visit file s records assumptions collection ++ walkValue visit file s records assumptions initial ++
      walkBranch visit file ((accumulator.text, none) :: (item.text, none) :: s)
        (bindUnknown (bindUnknown records item.text ((file.iterationItem? collectionType).getD "")) accumulator.text "")
        (forgetSumName accumulator.text (forgetSumName item.text assumptions)) body
  | .ifValue op left right operandType yes no _ =>
    walkValue visit file s records assumptions left ++ walkValue visit file s records assumptions right ++
      walkBranch visit file (refineBranch file s operandType op.op true left right)
        (refineRecordBranch file records operandType op.op true left right) assumptions yes ++
      walkBranch visit file (refineBranch file s operandType op.op false left right)
        (refineRecordBranch file records operandType op.op false left right) assumptions no
  | _ => []
termination_by sizeOf value

def walkArguments (visit : WalkVisitor α) (file : File) (s : Scope) (records : RecordScope) (assumptions : List Predicate) : List Value → List α
  | [] => []
  | v :: vs => walkValue visit file s records assumptions v ++ walkArguments visit file s records assumptions vs
termination_by values => sizeOf values

def walkFields (visit : WalkVisitor α) (file : File) (s : Scope) (records : RecordScope) (assumptions : List Predicate) : List (Name × Value) → List α
  | [] => []
  | (_, v) :: vs => walkValue visit file s records assumptions v ++ walkFields visit file s records assumptions vs
termination_by fields => sizeOf fields

def walkBranch (visit : WalkVisitor α) (file : File) (s : Scope) (records : RecordScope) (assumptions : List Predicate) : ConditionalBranch Value → List α
  | ⟨none, value⟩ => walkValue visit file s records assumptions value
  | ⟨some steps, value⟩ => walkBody visit file value s records assumptions steps
termination_by branch => sizeOf branch

def walkArms (visit : WalkVisitor α) (file : File) (s : Scope) (records : RecordScope) (assumptions : List Predicate) : List (MatchArm Value) → List α
  | [] => []
  | ⟨_, none, ret⟩ :: rest => walkValue visit file s records assumptions ret ++ walkArms visit file s records assumptions rest
  | ⟨_, some steps, ret⟩ :: rest => walkBody visit file ret s records assumptions steps ++ walkArms visit file s records assumptions rest
termination_by arms => sizeOf arms

def walkBody (visit : WalkVisitor α) (file : File) (ret : Value) : Scope → RecordScope → List Predicate → List Step → List α
  | s, records, assumptions, [] => walkValue visit file s records assumptions ret
  | s, records, assumptions, .bind n t v :: rest =>
    walkValue visit file s records assumptions v ++
      walkBody visit file ret (bindWalkLocal file s records n t v) (bindWalkRecord file s records n t v)
        (visit.onBinding s records assumptions n v ++ forgetSumName n.text assumptions) rest
  | s, records, assumptions, .call _ _ args :: rest =>
    walkArguments visit file s records assumptions args ++ walkBody visit file ret s records assumptions rest
  | s, records, assumptions, .ask n t _ _ args :: rest =>
    walkArguments visit file s records assumptions args ++
      walkBody visit file ret ((n.text, none) :: s)
        (bindUnknown records n.text t.text)
        (forgetSumName n.text assumptions) rest
termination_by _ _ _ steps => sizeOf ret + sizeOf steps
end

def walkTest (visit : WalkVisitor α) (file : File) :
    Scope → RecordScope → List Predicate → List TestLine → List α
  | _, _, _, [] => []
  | s, records, assumptions, .bind n t v :: rest =>
    walkValue visit file s records assumptions v ++
      walkTest visit file (bindWalkLocal file s records n t v) (bindWalkRecord file s records n t v)
        (visit.onBinding s records assumptions n v ++ forgetSumName n.text assumptions) rest
  | s, records, assumptions, .run _ args :: rest =>
    walkArguments visit file s records assumptions args ++ walkTest visit file s records assumptions rest
  | s, records, assumptions, .answer _ _ args v :: rest =>
    walkArguments visit file s records assumptions args ++ walkValue visit file s records assumptions v ++
      walkTest visit file s records assumptions rest

/-- A typed parameter starts within its declared integer representation. -/
def entryParameterBounds (file : File) (p : ParamDecl) : Option Bounds :=
  if intBacked file p.type.text then some (input (file.integerStorage p.type.text) []) else none

def entryScope (file : File) (params : List ParamDecl) : Scope :=
  params.map fun p => (p.name.text, entryParameterBounds file p)

def EntryInputs (file : File) : List ParamDecl → List Result → Prop
  | [], [] => True
  | p :: ps, r :: rs => (∀ b, entryParameterBounds file p = some b → b.contains r) ∧ EntryInputs file ps rs
  | _, _ => False

/-- Typed inputs establish the initial ranges, including the input used
by integer predicates before a function has any other evidence. -/
theorem entryScope_sound (file : File) (params : List ParamDecl) (args : List Result)
    (inputs : EntryInputs file params args) : Models (entryScope file params) (bindParams params args) := by
  induction params generalizing args with
  | nil =>
    cases args
    · exact empty_models
    · contradiction
  | cons p ps ih =>
    cases args with
    | nil => contradiction
    | cons r rs => exact (ih rs inputs.2).bind p.name.text inputs.1

/-- A contracted function starts with all its permitted integer inputs, within
their types' ranges. Other functions start from their parameter types. -/
def callerScope (file : File) (f : FnDecl) : Scope :=
  if usesFieldRanges file f then contractScope file f else
  match !f.pre.isEmpty || f.post.any (·.fields.isNone), f.params with
  | true, [p] => [(p.name.text, some (paramInput file p.type.text f.pre))]
  | true, _ => contractScope file f
  | _, _ => entryScope file f.params

/-- Without a numeric contract, well-represented inputs model the caller's starting scope. -/
theorem callerScope_typed_sound {file : File} {f : FnDecl} {args : List Result}
    (noPre : f.pre = []) (noNumericPost : f.post.any (·.fields.isNone) = false)
    (noRanges : usesFieldRanges file f = false)
    (inputs : EntryInputs file f.params args) :
    Models (callerScope file f) (bindParams f.params args) := by
  simpa [callerScope, noPre, noNumericPost, noRanges] using entryScope_sound file f.params args inputs

/-- Every admitted argument represents the bounds assumed inside its caller. -/
theorem callerScope_sound {file : File} {f : FnDecl} {p : ParamDecl} {c : Predicate}
    (hp : f.params = [p]) (hc : c ∈ f.pre) {x : Int} (hx : Admitted (file.integerStorage p.type.text) f.pre x)
    (inRange : InTypeRange file p.type.text x) (noRanges : usesFieldRanges file f = false) :
    Models (callerScope file f) (bindParams f.params [.number x]) := by
  have nonempty : f.pre.isEmpty = false := by
    cases he : f.pre <;> simp_all
  simp only [callerScope, noRanges, Bool.false_eq_true, ↓reduceIte, hp, nonempty, bindParams, Bool.not_false,
    Bool.true_or]
  exact empty_models.bind _ (by intro i hi; cases hi; exact paramInput_contains hx inRange)

/-- Visit every syntactic context in which a value occurs. -/
def walkFileValuesWithBindings (file : File) (visit : WalkVisitor α) : List α :=
  file.decls.flatMap fun
    | .value v => walkValue visit file [] emptyRecords [] v.value
    | .fn f => walkBody visit file f.returnValue (callerScope file f) { paramRecords file f with guards := parameterGuards f.params }
        (f.pre ++ f.relations) f.steps
    | .op { form := .defined _ a b body, .. } => walkValue visit file [(a.text, none), (b.text, none)] emptyRecords [] body
    | .test t => walkTest visit file [] emptyRecords [] t.lines
    | _ => []

def walkFileValues (file : File) (visit : VisitValue α) : List α :=
  walkFileValuesWithBindings file { onValue := visit }

def obligations (file : File) : List Obligation :=
  walkFileValues file fun s records assumptions value =>
    match value with
    | .call fn args => obligation file s records assumptions fn.text args
    | .method target fn args receiver =>
      obligation file s records assumptions (methodKey receiver fn.text) (target :: args)
    | _ => []

/-- Project the visible names, respecting shadowing even by an unknown value. -/
def known (scope : Scope) : List (String × Bounds) :=
  (scope.map Prod.fst).eraseDups.filterMap fun name =>
    (scope.lookup name).join.map fun bounds => (name, bounds)

/-- Every displayed bound applies in every environment modeled by the scope. -/
theorem known_sound {scope : Scope} {env : Env} (hs : Models scope env)
    {name : String} {bounds : Bounds} (h : (name, bounds) ∈ known scope) :
    ∃ r, env.lookup name = some r ∧ bounds.contains r := by
  obtain ⟨key, _, hk⟩ := List.mem_filterMap.mp h
  cases hl : scope.lookup key with
  | none => simp [hl] at hk
  | some opt =>
    cases opt with
    | none => simp [hl] at hk
    | some b =>
      simp [hl] at hk
      obtain ⟨rfl, rfl⟩ := hk
      simpa [hl] using hs key

def bodyFacts (file : File) (ret : Value) : Scope → List Step → List (Position × Scope)
  | s, [] => [(ret.position, s)]
  | s, .bind n t v :: rest =>
    (n.position, s) :: bodyFacts file ret (bindLocal file s n t v) rest
  | s, .call c _ _ :: rest => (c.position, s) :: bodyFacts file ret s rest
  | s, .ask n _ _ _ _ :: rest =>
    (n.position, s) :: bodyFacts file ret ((n.text, none) :: s) rest

def testFacts (file : File) : Scope → List TestLine → List (Position × Scope)
  | _, [] => []
  | s, .bind n t v :: rest =>
    (n.position, s) :: testFacts file (bindLocal file s n t v) rest
  | s, .run n _ :: rest => (n.position, s) :: testFacts file s rest
  | s, .answer n _ _ _ :: rest => (n.position, s) :: testFacts file s rest

/-- Visible ranges immediately before each function step, test step and return.
Bindings and platform answers are anchored at the name they introduce. -/
def facts (file : File) : List (Position × List (String × Bounds)) :=
  (file.decls.flatMap fun
    | .fn f => bodyFacts file f.returnValue (callerScope file f) f.steps
    | .test t => testFacts file [] t.lines
    | _ => []).map fun (pos, scope) => (pos, known scope)

/-- Mark the first token of the argument, including when a name resolves to
a different literal or an expression is outside this slice. -/
def firstToken : Value → String
  | .path n _ | .call n _ | .tag n _ | .convert n _ => n.text
  | .number text _ => text
  | .binary _ left _ | .range left _ _ | .listAppend left .. | .method left .. => firstToken left
  | .list .. => "["
  | .parts .. => "("
  | .decimal digits _ => digits
  | .text .. => "\""
  | .matchValue .. | .matchCall .. => "match"
  | .ifValue .. => "if"
  | .forValue .. => "for"

private def obligationEstimate (file : File) (o : Obligation) : Estimate :=
  let argument := estimateCall file o.scope o.type o.arg
  match o.receiver with
  | none =>
    match o.field with
    | some field =>
      if o.pre.fieldTail.isEmpty then
        fieldWithType file o.type field o.arg (receiverFieldEstimate file o.scope o.records o.type field o.arg)
      else
        match recordPathEstimate file o.scope o.records o.type (field :: o.pre.fieldTail) o.arg with
        | .unknown => nestedFieldEstimate file o.scope (field :: o.pre.fieldTail) o.type o.arg
        | known => known
    | none => estimateCallIn file o.scope (comparedFields o.records) o.type o.arg
  | some (receiver, ty, field) =>
    match receiverFieldEstimate file o.scope o.records ty field receiver, argument with
    | .known left, .known right => .known ⟨left.lo + right.lo, left.hi + right.hi⟩
    | .overflow op rep, _ | _, .overflow op rep => .overflow op rep
    | _, _ => .unknown

private def matchesForwardedSum (root arg field : Name) (target source : Predicate) : Bool :=
  matchesSumRequirement root field (.parameter arg) source &&
    (clauseEvidence source).proves target

private def forwardedEvidence (file : File) (o : Obligation) : Option Evidence :=
  match o.receiver, o.arg with
  | some (.path root [], ty, field), .path arg [] =>
    if (choiceOf? file ty root.text).isNone && (choiceOf? file o.type arg.text).isNone then
      (o.assumptions.find? (matchesForwardedSum root arg field o.pre)).map clauseEvidence
    else none
  | _, _ => none

private theorem forwardedEvidence_sound {file : File} {o : Obligation} {evidence : Evidence}
    {receiver : Value} {ty : String} {field : Name} {env : Env} {record argument : Result} {withMatch : Bool}
    (known : forwardedEvidence file o = some evidence) (sum : o.receiver = some (receiver, ty, field))
    (assumptions : SumModels o.assumptions env)
    (left : SourceEvaluates file withMatch env receiver ty record)
    (right : SourceEvaluates file withMatch env o.arg o.type argument) :
    ∃ x y, record.project [field] = some (.number x) ∧ argument = .number y ∧ Holds o.pre (x + y) := by
  cases receiver <;> cases argShape : o.arg <;> try simp [forwardedEvidence, sum, argShape] at known
  case path.path root parts arg argParts =>
    cases parts <;> cases argParts <;> try simp [forwardedEvidence, sum, argShape] at known
    obtain ⟨⟨leftNoTag, rightNoTag⟩, source, found, _⟩ := known
    have checked := List.find?_some found
    have member := List.mem_of_find?_eq_some found
    cases fields : source.sumField with
    | none => simp [matchesForwardedSum, matchesSumRequirement, fields] at checked
    | some sourceField =>
      cases addend : source.addend with
      | none => simp [matchesForwardedSum, matchesSumRequirement, fields, addend] at checked
      | some value =>
        cases value with
        | literal => simp [matchesForwardedSum, matchesSumRequirement, fields, addend] at checked
        | parameter sourceArg =>
          simp [matchesForwardedSum, matchesSumRequirement, fields, addend] at checked
          obtain ⟨⟨⟨rootEq, fieldEq⟩, argEq⟩, proves⟩ := checked
          obtain ⟨original, x, y, sourceRoot, projected, sourceValue, holds⟩ :=
            assumptions source member sourceField sourceArg fields addend
          have leftEq := evaluatedBoundName leftNoTag (by simpa [rootEq] using sourceRoot) left
          have rightEq := evaluatedBoundName rightNoTag (by simpa [← argEq] using sourceValue)
            (argShape ▸ right)
          refine ⟨x, y, ?_, rightEq, Evidence.proves_sound proves ((clauseEvidence_iff source _).mpr holds)⟩
          rw [leftEq]
          cases original <;> simpa [Result.project, fieldEq] using projected

private def fieldEvidenceFor (file : File) (o : Obligation) : Option Evidence :=
  match o.receiver, o.field with
  | none, some field =>
    if o.pre.fieldTail.isEmpty then
      initializerFieldEvidence (rangeFieldEvidence file) file o.scope o.records o.type field o.arg
    else none
  | _, _ => none

private theorem fieldEvidenceFor_sound {file : File} {o : Obligation} {field : Name}
    {e : Evidence} {env : Env} {r : Result} {withMatch : Bool}
    (known : fieldEvidenceFor file o = some e) (ordinary : o.receiver = none)
    (onField : o.field = some field) (proves : e.proves o.pre = true)
    (listOK : ListOK file) (hs : Models o.scope env) (records : RecordModels o.records env)
    (facts : RecordEvidenceModels file o.records env)
    (ev : SourceEvaluates file withMatch env o.arg o.type r) (shape : HasShape file r o.type) :
    ∃ x, r.project (field :: o.pre.fieldTail) = some (.number x) ∧ Holds o.pre x := by
  simp only [fieldEvidenceFor, ordinary, onField] at known
  split at known <;> try contradiction
  rename_i single
  obtain ⟨x, projected, contains⟩ :=
    initializerFieldEvidence_sound (rangeFieldEvidence_sound listOK) hs records facts known ev (.inl shape)
  exact ⟨x, by simpa [List.isEmpty_iff.mp single] using projected, Evidence.proves_sound proves contains⟩

/-- What the conditions around a call say of the number it requires: the argument, or
the field of it that the requirement names. -/
private def conditionLimits (file : File) (o : Obligation) : List (Comparison × Int) :=
  match o.receiver, o.arg with
  | none, .path root parts =>
    if (choiceOf? file o.type root.text).isNone then
      RelationalGuards.limitsAt o.records.relations ⟨root.text, (parts ++ o.required).map Name.text⟩
    else []
  | _, _ => []

private theorem conditionLimits_sound {file : File} {o : Obligation} {env : Env} {r : Result} {withMatch : Bool}
    {op : Comparison} {n : Int} (known : (op, n) ∈ conditionLimits file o)
    (limited : RelationalGuards.Limited o.records.relations env)
    (aliases : RelationalGuards.AliasModels o.records.relations env)
    (ev : SourceEvaluates file withMatch env o.arg o.type r) :
    ∃ x, r.project o.required = some (.number x) ∧ RelationalGuards.compare op x n = true := by
  unfold conditionLimits at known
  split at known
  · rename_i root parts _ shape
    split at known
    · rename_i noChoice
      obtain ⟨x, read, holds⟩ := RelationalGuards.limitsAt_sound limited aliases known
      rw [shape] at ev
      exact ⟨x, RelationalGuards.read_evaluated_path (by simpa using noChoice) read ev, holds⟩
    · simp at known
  · simp at known

/-- The known range, where there is one, with what the conditions add. -/
private def limitedRange (file : File) (o : Obligation) : Evidence :=
  meetAll (conditionLimits file o) (match obligationEstimate file o with
    | .known b => b.evidence
    | _ => { lo := none, hi := none })

/-- The number a requirement leaves out, when a condition does too. -/
private def leftOut (file : File) (o : Obligation) : Option Int :=
  if (conditionLimits file o).contains (.ne, threshold o.pre) then some (threshold o.pre) else none

/-- What the known range and the conditions around the call prove together. -/
private def conditionEvidence (file : File) (o : Obligation) : Option Evidence :=
  if (conditionLimits file o).isEmpty then none else
  let evidence := { limitedRange file o with excluded := leftOut file o }
  if evidence.proves o.pre then some evidence else none

private theorem conditionEvidence_sound {file : File} {o : Obligation} {env : Env} {r : Result}
    {withMatch : Bool} {evidence : Evidence} (known : conditionEvidence file o = some evidence)
    (limited : RelationalGuards.Limited o.records.relations env)
    (aliases : RelationalGuards.AliasModels o.records.relations env)
    (estimate : ∀ b, obligationEstimate file o = .known b →
      ∃ x, r.project o.required = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi)
    (ev : SourceEvaluates file withMatch env o.arg o.type r) :
    ∃ x, r.project o.required = some (.number x) ∧ Holds o.pre x := by
  unfold conditionEvidence at known
  dsimp only at known
  split at known <;> try contradiction
  rename_i some_
  split at known <;> try contradiction
  rename_i proves
  obtain ⟨⟨op, n⟩, present⟩ := List.exists_mem_of_ne_nil _ (by simpa using some_)
  obtain ⟨x, projected, _⟩ := conditionLimits_sound present limited aliases ev
  have holds : ∀ op n, (op, n) ∈ conditionLimits file o → RelationalGuards.compare op x n = true := by
    intro op n member
    obtain ⟨y, same, holds⟩ := conditionLimits_sound member limited aliases ev
    rw [projected] at same
    cases same
    exact holds
  have within : (limitedRange file o).contains x := by
    refine meetAll_contains ?_ holds
    split
    · rename_i b bound
      obtain ⟨y, same, lo, hi⟩ := estimate b bound
      rw [projected] at same
      cases same
      exact Bounds.evidence_contains lo hi
    · simp [Evidence.contains]
  refine ⟨x, projected, Evidence.proves_sound proves ⟨within.1, within.2.1, ?_⟩⟩
  intro n found
  dsimp only [leftOut] at found
  split at found <;> try contradiction
  rename_i member
  cases found
  simpa [RelationalGuards.compare] using holds .ne _ (List.contains_iff_mem.mp member)

private theorem plainEstimate_sound {file : File} {o : Obligation} (ordinary : o.receiver = none)
    (plain : o.field = none) {env : Env} {r : Result} {withMatch : Bool} {b : Bounds}
    (hs : Models o.scope env) (records : RecordModels o.records env)
    (limited : RelationalGuards.Limited o.records.relations env)
    (aliases : RelationalGuards.AliasModels o.records.relations env)
    (ev : SourceEvaluates file withMatch env o.arg o.type r) (known : obligationEstimate file o = .known b) :
    ∃ x, r.project o.required = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
  obtain ⟨x, rfl, lo, hi⟩ := estimateCallIn_sound hs (comparedFields_sound records limited aliases) _
    (by simpa [obligationEstimate, ordinary, plain] using known) ev
  exact ⟨x, by simp [Obligation.required, plain, Result.project], lo, hi⟩

private theorem fieldEstimate_sound {file : File} {o : Obligation} (ordinary : o.receiver = none)
    {field : Name} (onField : o.field = some field) {env : Env} {r : Result} {withMatch : Bool} {b : Bounds}
    (hs : Models o.scope env) (records : RecordModels o.records env) (listOK : ListOK file)
    (shape : HasShape file r o.type) (ev : SourceEvaluates file withMatch env o.arg o.type r)
    (known : obligationEstimate file o = .known b) :
    ∃ x, r.project o.required = some (.number x) ∧ b.lo ≤ x ∧ x ≤ b.hi := by
  simp only [Obligation.required, onField]
  by_cases single : o.pre.fieldTail.isEmpty = true
  · obtain ⟨x, projected, lo, hi⟩ := fieldWithType_sound
      (fun b known => receiverFieldEstimate_sound known hs records ev) ev
      (by simpa [obligationEstimate, ordinary, onField, single] using known)
    exact ⟨x, by simpa [List.isEmpty_iff.mp single] using projected, lo, hi⟩
  · cases localBound : recordPathEstimate file o.scope o.records o.type (field :: o.pre.fieldTail) o.arg with
    | unknown =>
      exact nestedFieldEstimate_sound
        (by simpa [obligationEstimate, ordinary, onField, single, localBound] using known) hs ev listOK shape
    | overflow => simp [obligationEstimate, ordinary, onField, single, localBound] at known
    | known bound =>
      have same : bound = b := by simpa [obligationEstimate, ordinary, onField, single, localBound] using known
      subst bound
      exact recordPathEstimate_sound localBound hs records ev

/-- What proves a requirement on the argument itself, though an end of it is not known. -/
private def plainEvidence (file : File) (o : Obligation) : Option Evidence :=
  match o.receiver, o.field with
  | none, none => valueEvidence file o.scope o.records o.type o.arg
  | _, _ => none

/-- The known ends, and the numbers between them that a condition leaves out. -/
private def describeRange (file : File) (o : Obligation) : Option String :=
  let range := (plainEvidence file o).getD (limitedRange file o)
  let ends := match range.lo, range.hi with
    | some lo, some hi => some s!"the known range is {lo} to {hi}"
    | some lo, none => some s!"the known lower bound is {lo}"
    | none, some hi => some s!"the known upper bound is {hi}"
    | none, none => none
  let inside := ((conditionLimits file o).filterMap fun (op, n) =>
    if op == .ne && range.lo.all (· < n) && range.hi.all (n < ·) then some n else none).eraseDups
  let left := String.intercalate ", " (inside.reverse.map toString)
  match ends, inside with
  | ends, [] => ends
  | some ends, _ => some s!"{ends}, except {left}"
  | none, _ => some s!"the only number known to be left out is {left}"

/-- No proof is a compile-time failure, distinct from a known false comparison. -/
private def numericArgumentOutcome (file : File) (o : Obligation) : Outcome :=
  match forwardedEvidence file o with
  | some evidence => .proved evidence
  | none =>
  match conditionEvidence file o with
  | some evidence => .proved evidence
  | none =>
  match (plainEvidence file o).filter (·.proves o.pre) with
  | some evidence => .proved evidence
  | none =>
    let bad := fun (why : String) => Outcome.failed {
      id := ErrorId.K4, position := o.arg.position, found := Found.text (firstToken o.arg)
      message := s!"cannot establish `{describe o.pre}` for `{o.fn}`: {why}"
      fix := "pass a value known to meet the requirement or strengthen the caller’s requirement" }
    match obligationEstimate file o with
    | .unknown =>
      match fieldEvidenceFor file o with
      | some e =>
        if e.proves o.pre then .proved e
        else bad (((e.lo.map (fun lo => s!"the known lower bound is {lo}")).orElse
          fun _ => e.hi.map (fun hi => s!"the known upper bound is {hi}")).getD
          "the available bounds do not prove the requirement")
      | none => bad ((describeRange file o).getD <| match o.field with
        | some field => s!"nothing is known of this argument's `{field.text}`; pass a record written here, a name bound to one or to a call that meets its requirements, or a parameter whose own requirement bounds `{field.text}`; for a record from a platform, give the field's type a range, such as `int in 0..<100`"
        | none => "there is no known range that establishes the requirement")
    | .overflow op rep => .failed {
        id := .K6, position := op.position, found := .text op.op.symbol
        message := s!"`{op.op.symbol}` in the argument to `{o.fn}` may exceed the range of `{rep}`"
        fix := "restrict the inputs or change the arithmetic" }
    | .known b =>
      if b.evidence.proves o.pre then .proved b.evidence
      else
        match (fieldEvidenceFor file o).filter (·.proves o.pre) with
        | some e => .proved e
        | none => bad ((describeRange file o).getD s!"the known range is {b.lo} to {b.hi}")

private def literalFieldOutcome (file : File) (o : Obligation) (field : Name) (literal : Value) : Outcome :=
  let bad := fun (why : String) => Outcome.failed {
    id := .K4, position := o.arg.position, found := Found.text (firstToken o.arg)
    message := s!"cannot establish `{describe o.pre}` for `{o.fn}`: {why}"
    fix := "pass a record with a known field value that meets the requirement" }
  let path := field :: o.pre.fieldTail
  let expected := (followParts file o.type path).bind fun ty => contractLiteralResult file ty literal
  match expected, literalRecordValue file o.records.literals path o.type o.arg with
  | some expected, some actual =>
    if fieldLiteralHolds o.pre.comparison expected actual then .proved { lo := none, hi := none }
    else bad s!"the known field value is {actual.show}"
  | _, _ => bad "the field value is unknown"

def argumentOutcome (file : File) (o : Obligation) : Outcome :=
  match o.receiver, o.field, o.pre.fieldLiteral with
  | none, some field, some literal => literalFieldOutcome file o field literal
  | _, _, _ => numericArgumentOutcome file o

def argumentCheck (file : File) (o : Obligation) : Check :=
  ⟨.requiresAtCall, o.fn, o.pre, o.arg.position, argumentOutcome file o⟩

def preChecks (file : File) : List Check :=
  (obligations file).map (argumentCheck file)

def preErrors (file : File) : List Error :=
  (preChecks file).filterMap Check.error?

/-- A successful call proves its requirement for every argument evaluation
represented by its scope. -/
theorem argumentCheck_sound {withMatch : Bool} (file : File) (o : Obligation)
    (h : (argumentCheck file o).error? = none) (ordinary : o.receiver = none) (plain : o.field = none)
    {env : Env} {r : Result}
    (here : KnownAt o.scope o.records env)
    (he : SourceEvaluates file withMatch env o.arg o.type r) :
    ∃ x, r = .number x ∧ Holds o.pre x := by
  have known := here
  obtain ⟨hs, records, guards, relations, limited⟩ := here
  have aliases := relations.2
  change (argumentOutcome file o).error? = none at h
  simp only [argumentOutcome, numericArgumentOutcome, forwardedEvidence, ordinary, plain] at h
  split at h
  · obtain ⟨x, projected, holds⟩ := conditionEvidence_sound (by assumption) limited aliases
      (fun _ known => plainEstimate_sound ordinary plain hs records limited aliases he known) he
    exact ⟨x, by simpa [Obligation.required, plain, Result.project] using projected, holds⟩
  split at h
  · rename_i proved
    obtain ⟨evidence, proves⟩ := Option.filter_eq_some_iff.mp proved
    obtain ⟨x, same, within⟩ := valueEvidence_sound o.arg known
      (by simpa [plainEvidence, ordinary, plain] using evidence) he
    exact ⟨x, same, Evidence.proves_sound proves within⟩
  split at h
  · simp [fieldEvidenceFor, ordinary, plain, Outcome.error?] at h
  · contradiction
  · rename_i b ha
    split at h
    · rename_i hlo
      obtain ⟨x, projected, hloX, hhiX⟩ := plainEstimate_sound ordinary plain hs records limited aliases he ha
      exact ⟨x, by simpa [Obligation.required, plain, Result.project] using projected, Evidence.proves_sound hlo (Bounds.evidence_contains hloX hhiX)⟩
    · simp [fieldEvidenceFor, ordinary, plain, Outcome.error?] at h

/-- A proved field requirement holds for the field of the evaluated argument. -/
theorem fieldArgumentCheck_sound {withMatch : Bool} (file : File) (o : Obligation)
    (h : (argumentCheck file o).error? = none) (ordinary : o.receiver = none) {field : Name}
    (onField : o.field = some field) (numeric : o.pre.fieldLiteral = none) {env : Env} {r : Result}
    (here : KnownAt o.scope o.records env)
    (facts : RecordEvidenceModels file o.records env) (shape : HasShape file r o.type)
    (listOK : ListOK file)
    (he : SourceEvaluates file withMatch env o.arg o.type r) :
    ∃ x, r.project (field :: o.pre.fieldTail) = some (.number x) ∧ Holds o.pre x := by
  obtain ⟨hs, records, guards, relations, limited⟩ := here
  have aliases := relations.2
  change (argumentOutcome file o).error? = none at h
  simp only [argumentOutcome, numericArgumentOutcome, forwardedEvidence, ordinary, onField, numeric] at h
  split at h
  · simpa [Obligation.required, onField] using conditionEvidence_sound (by assumption) limited aliases
      (fun _ known => fieldEstimate_sound ordinary onField hs records listOK shape he known) he
  have nothing : plainEvidence file o = none := by simp [plainEvidence, ordinary, onField]
  simp only [nothing, Option.filter_none] at h
  split at h
  · split at h <;> try contradiction
    split at h <;> try contradiction
    exact fieldEvidenceFor_sound (by assumption) ordinary onField (by assumption) listOK hs records facts he shape
  · contradiction
  · rename_i b ha
    split at h
    · rename_i hlo
      obtain ⟨x, projected, lo, hi⟩ := fieldEstimate_sound ordinary onField hs records listOK shape he ha
      exact ⟨x, by simpa [Obligation.required, onField] using projected,
        Evidence.proves_sound hlo (Bounds.evidence_contains lo hi)⟩
    · have accepted : ∃ e, fieldEvidenceFor file o = some e ∧ e.proves o.pre = true := by
        cases found : fieldEvidenceFor file o with
        | none => simp [found, Outcome.error?] at h
        | some e =>
          by_cases proves : e.proves o.pre = true
          · exact ⟨e, rfl, proves⟩
          · simp [found, Option.filter, proves, Outcome.error?] at h
      obtain ⟨e, found, proves⟩ := accepted
      exact fieldEvidenceFor_sound found ordinary onField proves listOK hs records facts he shape

/-- An accepted field literal requirement holds for the projected value. -/
theorem literalFieldArgumentCheck_sound {file : File} {o : Obligation} {field : Name}
    {written : Value} {env : Env} {r : Result} {withMatch : Bool}
    (checked : (argumentCheck file o).error? = none)
    (ordinary : o.receiver = none) (onField : o.field = some field)
    (literal : o.pre.fieldLiteral = some written)
    (model : LiteralFieldsModel o.records.literals env)
    (ev : SourceEvaluates file withMatch env o.arg o.type r) :
    ∃ expected actual,
      ((followParts file o.type (field :: o.pre.fieldTail)).bind fun ty => contractLiteralResult file ty written) =
        some expected ∧
      r.project (field :: o.pre.fieldTail) = some actual ∧
      fieldLiteralHolds o.pre.comparison expected actual = true := by
  change (argumentOutcome file o).error? = none at checked
  simp only [argumentOutcome, ordinary, onField, literal, literalFieldOutcome] at checked
  split at checked <;> try contradiction
  rename_i expected actual expectedKnown actualKnown
  split at checked <;> try contradiction
  exact ⟨expected, actual, expectedKnown, literalRecordValue_sound model actualKnown ev, by assumption⟩

/-- Every proved sum obligation holds for the mathematical sum of the two evaluated operands. -/
theorem sumArgumentCheck_sound {withMatch : Bool} (file : File) (o : Obligation)
    (passed : (argumentCheck file o).error? = none)
    {receiver : Value} {ty : String} {field : Name}
    (sum : o.receiver = some (receiver, ty, field))
    {env : Env} {record argument : Result} (hs : Models o.scope env)
    (records : RecordModels o.records env) (assumptions : SumModels o.assumptions env)
    (left : SourceEvaluates file withMatch env receiver ty record)
    (right : SourceEvaluates file withMatch env o.arg o.type argument) :
    ∃ x y, record.project [field] = some (.number x) ∧ argument = .number y ∧ Holds o.pre (x + y) := by
  change (argumentOutcome file o).error? = none at passed
  simp only [argumentOutcome, sum, numericArgumentOutcome] at passed
  split at passed
  · exact forwardedEvidence_sound (by assumption) sum assumptions left right
  · try dsimp only at passed
    have nothing : conditionEvidence file o = none := by simp [conditionEvidence, conditionLimits, sum]
    have neither : plainEvidence file o = none := by simp [plainEvidence, sum]
    simp only [nothing, neither, Option.filter_none] at passed
    split at passed
    · simp [fieldEvidenceFor, sum, Outcome.error?] at passed
    · contradiction
    · rename_i b known
      split at passed <;> try (simp [fieldEvidenceFor, sum, Outcome.error?] at passed)
      rename_i proves
      unfold obligationEstimate at known
      simp only [sum] at known
      generalize hl : receiverFieldEstimate file o.scope o.records ty field receiver = l at known
      generalize hr : estimateCall file o.scope o.type o.arg = r at known
      cases l <;> cases r <;> simp at known
      rename_i lb rb
      cases known
      obtain ⟨x, hx, loX, hiX⟩ := receiverFieldEstimate_sound hl hs records left
      obtain ⟨y, hy, loY, hiY⟩ := estimateCall_sound hs _ hr right
      exact ⟨x, y, hx, hy, Evidence.proves_sound proves
        (Bounds.evidence_contains (by dsimp; omega) (by dsimp; omega))⟩

/-- A successful file check contains no rejected obligation. -/
theorem obligation_passed (file : File) (ok : preErrors file = [])
    (o : Obligation) (mem : o ∈ obligations file) : (argumentCheck file o).error? = none := by
  have hm : argumentCheck file o ∈ preChecks file := List.mem_map.mpr ⟨o, mem, rfl⟩
  cases e : (argumentCheck file o).error? with
  | none => rfl
  | some err =>
    have := List.mem_filterMap.mpr ⟨_, hm, e⟩
    change err ∈ preErrors file at this
    rw [ok] at this
    contradiction

/-- Every collected call that passes meets its requirement for every evaluation
of its argument in an environment represented by its lexical scope. -/
theorem preconditions_sound {withMatch : Bool} (file : File) (ok : preErrors file = [])
    (o : Obligation) (mem : o ∈ obligations file) (ordinary : o.receiver = none) (plain : o.field = none)
    {env : Env} {r : Result}
    (here : KnownAt o.scope o.records env)
    (he : SourceEvaluates file withMatch env o.arg o.type r) :
    ∃ x, r = .number x ∧ Holds o.pre x := by
  exact argumentCheck_sound file o (obligation_passed file ok o mem) ordinary plain here he

end Buttermilk.Verification
