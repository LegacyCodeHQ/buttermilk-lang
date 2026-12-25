import Buttermilk.EveryItem
import Buttermilk.KeyedErasure

/-!
# A guarantee for every item of a returned list

`ensures row.heading >= today for row in result when row.milestone.progress == open`
(notebook: reference/verification, A guarantee for every item returned). A list has it
where each item put in it does: the empty list, a list written out, one that has it with an
item appended, and a fold whose start has it and whose turns keep it. An item written as a
record is read by the values written for its parts, so the comparison and the condition
become ones about the names in scope there, which `EveryItem` proves as it does a guarantee
about no list. A call has it where the function called guarantees as much.
-/

namespace Buttermilk.Verification.ReturnedItems

open EachCondition (Arg Operand Atom Cond Fact Names Ways AllGive answer keyOf named sideOf sideOf_result follow_result number_key
  branchWays armFact branchWays_sound armFact_sound)
open EveryItem (Goal Right Unchanged)
open RelationalReturns (Context BindingModels bodyDepth)

/-! ## An item as it is written -/

/-- The value written for a part, with the type it is read at. -/
private def written (fields : List (Name × Value)) (types : List String) (part : String) : Option (Value × String) :=
  ((fields.zip types).find? (·.1.1.text == part)).map fun (field, type) => (field.2, type)

private theorem written_sound {file : File} {env : Env} {part type : String} {v : Value} :
    ∀ {fields : List (Name × Value)} {types : List String} {results : List (String × Result)},
      written fields types part = some (v, type) → SourceEvaluatesFields file true env fields types results →
      ∃ r, results.lookup part = some r ∧ SourceEvaluates file true env v type r
  | [], _, _, found, _ => by simp [written] at found
  | (name, value) :: fields, _, _, found, .cons first rest => by
    simp only [written, List.zip_cons_cons, List.find?_cons] at found
    by_cases same : name.text = part
    · simp only [same, beq_self_eq_true, Option.map_some, Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨_, by simp [List.lookup_cons, same], first⟩
    · simp only [beq_eq_false_iff_ne.mpr same] at found
      obtain ⟨r, lookup, ev⟩ := written_sound (fields := fields) found rest
      exact ⟨r, by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm same)] using lookup, ev⟩

/-- What a part of a written value is, in terms of the names in scope. -/
private def partOf (file : File) (names : Names) : Nat → Value → String → List String → Option Operand
  | 0, _, _, _ => none
  | fuel + 1, .parts fields _, type, part :: rest =>
    match written fields (file.partTypes type) part with
    | some (v, t) => partOf file names fuel v t rest
    | none => none
  | fuel + 1, .tag tag fields, type, part :: rest =>
    match written fields (file.choicePartTypes type tag.text) part with
    | some (v, t) => partOf file names fuel v t rest
    | none => none
  | _ + 1, .tag tag _, _, [] => some (.is (.tag tag.text))
  | _ + 1, value, type, parts =>
    match sideOf file names type value with
    | none => none
    | some (.is key) => if parts.isEmpty then some (.is key) else none
    | some o => some (o.follow (named parts))

/-- An operand is what a part of a value leads to: the same value, or what it compares as. -/
private def Is (file : File) (env : Env) (item : Result) (o : Operand) (part : Option Result) : Prop :=
  (∃ key q, o = .is key ∧ part = some q ∧ keyOf q = some key) ∨ ((∀ key, o ≠ .is key) ∧ o.result file env item = part)

private theorem partOf_sound {file : File} {names : Names} {env : Env} {item : Result} (held : names.Hold file env env item) :
    ∀ fuel {value : Value} {type : String} {parts : List String} {o : Operand} {q : Result},
      partOf file names fuel value type parts = some o → SourceEvaluates file true env value type q →
      Is file env item o (q.project (named parts))
  | 0, _, _, _, _, _, known, _ => by simp [partOf] at known
  | fuel + 1, value, type, parts, o, q, known, ev => by
    unfold partOf at known
    split at known
    · contradiction
    · rename_i fields _ part rest same
      cases same
      split at known <;> try contradiction
      rename_i v t found
      cases ev with
      | parts evaluated =>
        obtain ⟨r, lookup, run⟩ := written_sound found evaluated
        simpa [named, Result.project, lookup] using partOf_sound held fuel known run
    · rename_i tag fields part rest same
      cases same
      split at known <;> try contradiction
      rename_i v t found
      cases ev with
      | tag evaluated =>
        obtain ⟨r, lookup, run⟩ := written_sound found evaluated
        simpa [named, Result.project, lookup] using partOf_sound held fuel known run
    · cases known
      cases ev with
      | tag _ => exact .inl ⟨_, _, rfl, rfl, rfl⟩
    · split at known <;> try contradiction
      · rename_i key side
        split at known <;> try contradiction
        rename_i whole
        cases known
        rcases sideOf_result held side ev with ⟨_, same, fits⟩ | result
        · cases same
          exact .inl ⟨_, q, rfl, by simp [List.isEmpty_iff.mp whole, named, Result.project], fits⟩
        · simp [Operand.result] at result
      · rename_i o' notIs side
        cases known
        rcases sideOf_result held side ev with ⟨key, same, _⟩ | result
        · exact absurd same (notIs key)
        · refine .inr ⟨?_, follow_result _ result⟩
          intro key
          cases o' <;> simp_all [Operand.follow]

private def placeArg (part : List String → Option Operand) : Arg → Option Arg
  | .item parts => (part parts).bind Operand.arg
  | a => some a

private def placeArgs (part : List String → Option Operand) : List Arg → Option (List Arg)
  | [] => some []
  | a :: as =>
    match placeArg part a, placeArgs part as with
    | some b, some more => some (b :: more)
    | _, _ => none

private def place (part : List String → Option Operand) : Operand → Option Operand
  | .item parts => part parts
  | .call fn args parts => (placeArgs part args).map (.call fn · parts)
  | o => some o

/-- A condition on an item, as one on the names in scope where it is written. -/
private def placeCond (part : List String → Option Operand) : Cond → Option Cond
  | .always => some .always
  | .atom a =>
    match place part a.left, place part a.right with
    | some l, some r => some (.atom ⟨l, a.signs, r⟩)
    | _, _ => none
  | .both a b =>
    match placeCond part a, placeCond part b with
    | some a, some b => some (.both a b)
    | _, _ => none
  | .either a b =>
    match placeCond part a, placeCond part b with
    | some a, some b => some (.either a b)
    | _, _ => none

/-- What a call on the right side is given. -/
private def placeOperand (part : List String → Option Operand) : Operand → Option Operand
  | .item parts =>
    match part parts with
    | some (.is (.int n)) => some (.is (.int n))
    | some (.is _) => none
    | o => o
  | .call .. => none
  | o => some o

private def placeOperands (part : List String → Option Operand) : List Operand → Option (List Operand)
  | [] => some []
  | o :: os =>
    match placeOperand part o, placeOperands part os with
    | some p, some more => some (p :: more)
    | _, _ => none

private def placeRight (part : List String → Option Operand) : Right → Option Right
  | .part field =>
    match part (field.map Name.text) with
    | some (.input name parts) => some (.input ⟨name, ⟨0, 0⟩⟩ (named parts))
    | _ => none
  | .input name parts => some (.input name parts)
  | .call fn args => (placeOperands part args).map (.call fn)

section Placed

variable {file : File} {inputs env : Env} {v : Result} {part : List String → Option Operand}

private def Agree (names : List String) (a b : Env) : Prop := ∀ name ∈ names, a.lookup name = b.lookup name

private theorem Agree.left {xs ys : List String} (h : Agree (xs ++ ys) inputs env) : Agree xs inputs env :=
  fun n m => h n (List.mem_append_left _ m)

private theorem Agree.right {xs ys : List String} (h : Agree (xs ++ ys) inputs env) : Agree ys inputs env :=
  fun n m => h n (List.mem_append_right _ m)

private theorem key_result {o : Operand} (free : ∀ key, o ≠ .is key) : o.key file env v = (o.result file env v).bind keyOf := by
  cases o <;> first | rfl | exact absurd rfl (free _)

private theorem Is.key {o : Operand} {q : Option Result} (is : Is file env v o q) : o.key file env v = q.bind keyOf := by
  rcases is with ⟨key, r, rfl, rfl, fits⟩ | ⟨free, result⟩
  · simp [EachCondition.Operand.key_is, fits]
  · rw [key_result free, result]

private theorem placeArg_sound (stands : ∀ p o, part p = some o → Is file env v o (v.project (named p))) {a b : Arg}
    (same : ∀ name parts, a = .input name parts → inputs.lookup name = env.lookup name) (known : placeArg part a = some b) :
    a.result inputs v = b.result env v := by
  cases a with
  | number => cases known; rfl
  | input name parts => cases known; simp [Arg.result, same name parts rfl]
  | item parts =>
    obtain ⟨o, known, arg⟩ := Option.bind_eq_some_iff.mp known
    rcases stands _ _ known with ⟨key, q, rfl, project, fits⟩ | ⟨_, result⟩
    · cases key <;> simp [Operand.arg] at arg
      subst arg
      simp [Arg.result, project, number_key fits]
    · cases o with
      | item | input => cases arg; exact result.symm
      | is key => cases key <;> simp_all
      | call => simp [Operand.arg] at arg

private def argReads (args : List Arg) : List String := args.flatMap fun | .input name _ => [name] | _ => []

private theorem placeArgs_sound (stands : ∀ p o, part p = some o → Is file env v o (v.project (named p))) :
    ∀ {as bs : List Arg}, Agree (argReads as) inputs env → placeArgs part as = some bs →
      Arg.results inputs v as = Arg.results env v bs
  | [], _, _, known => by cases known; rfl
  | a :: as, _, same, known => by
    simp only [placeArgs] at known
    split at known <;> try contradiction
    rename_i first later
    cases known
    simp only [argReads, List.flatMap_cons] at same
    simp only [Arg.results, placeArgs_sound stands same.right later,
      placeArg_sound stands (fun name parts is => same.left name (by simp [is])) first]

private theorem place_key (stands : ∀ p o, part p = some o → Is file env v o (v.project (named p))) {o p : Operand}
    (same : Agree o.inputs inputs env) (known : place part o = some p) : o.key file inputs v = p.key file env v := by
  cases o with
  | item parts => rw [(stands _ _ known).key]; rfl
  | is => cases known; rfl
  | input name parts => cases known; simp [Operand.key, Operand.result, same name (by simp [Operand.inputs])]
  | call fn args parts =>
    obtain ⟨more, placed, rfl⟩ := Option.map_eq_some_iff.mp known
    simp [Operand.key, Operand.result, placeArgs_sound stands same placed]

private theorem placeCond_sound (stands : ∀ p o, part p = some o → Is file env v o (v.project (named p))) :
    ∀ {c d : Cond}, Agree c.inputs inputs env → placeCond part c = some d → c.value file inputs v = d.value file env v
  | .always, _, _, known => by cases known; rfl
  | .atom a, _, same, known => by
    simp only [placeCond] at known
    split at known <;> try contradiction
    rename_i left right
    cases known
    simp only [Cond.value, Atom.value, place_key stands same.left left, place_key stands same.right right]
  | .both a b, _, same, known | .either a b, _, same, known => by
    simp only [placeCond] at known
    split at known <;> try contradiction
    rename_i left right
    cases known
    simp only [Cond.value, placeCond_sound stands same.left left, placeCond_sound stands same.right right]

private theorem placeOperand_sound (stands : ∀ p o, part p = some o → Is file env v o (v.project (named p))) {o p : Operand}
    (same : ∀ name parts, o = .input name parts → inputs.lookup name = env.lookup name) (known : placeOperand part o = some p)
    (q : Result) : o.Gives file inputs v q ↔ p.Gives file env v q := by
  cases o with
  | is => cases known; cases ‹EachCondition.Key› <;> rfl
  | input name parts => cases known; simp [Operand.Gives, Operand.result, same name parts rfl]
  | call => contradiction
  | item parts =>
    simp only [placeOperand] at known
    split at known <;> try contradiction
    · rename_i n found
      cases known
      rcases stands _ _ found with ⟨key, r, is, project, fits⟩ | ⟨free, _⟩
      · cases is
        simp [Operand.Gives, Operand.result, project, number_key fits, eq_comm]
      · exact absurd rfl (free _)
    · rename_i notInt notIs
      rcases stands _ _ known with ⟨key, r, rfl, _, _⟩ | ⟨free, result⟩
      · exact absurd known (notIs key)
      · cases p <;> first | exact absurd rfl (free _) | simp only [Operand.Gives, result]; rfl

private def operandReads (args : List Operand) : List String := args.flatMap fun | .input name _ => [name] | _ => []

private theorem placeOperands_sound (stands : ∀ p o, part p = some o → Is file env v o (v.project (named p))) :
    ∀ {os ps : List Operand}, Agree (operandReads os) inputs env → placeOperands part os = some ps →
      ∀ rs, AllGive file inputs v os rs ↔ AllGive file env v ps rs
  | [], _, _, known, rs => by cases known; cases rs <;> rfl
  | o :: os, _, same, known, rs => by
    simp only [placeOperands] at known
    split at known <;> try contradiction
    rename_i first later
    cases known
    simp only [operandReads, List.flatMap_cons] at same
    cases rs with
    | nil => rfl
    | cons r rs =>
      simp only [AllGive, placeOperands_sound stands same.right later rs,
        placeOperand_sound stands (fun name parts is => same.left name (by simp [is])) first r]

private theorem placeRight_sound (stands : ∀ p o, part p = some o → Is file env v o (v.project (named p))) {a b : Right}
    (same : Agree a.inputs inputs env) (known : placeRight part a = some b) (y : Int) :
    a.Gives file inputs v y ↔ b.Gives file env v y := by
  cases a with
  | part field =>
    simp only [placeRight] at known
    split at known <;> try contradiction
    rename_i name parts found
    cases known
    rcases stands _ _ found with ⟨_, _, is, _⟩ | ⟨_, result⟩
    · cases is
    · rw [EachCondition.named_text] at result
      simp only [Right.Gives, ← result, Operand.result]
  | input name parts => cases known; simp [Right.Gives, same name.text (by simp [Right.inputs])]
  | call fn args =>
    obtain ⟨more, placed, rfl⟩ := Option.map_eq_some_iff.mp known
    simp only [Right.Gives, placeOperands_sound stands same placed]

end Placed

/-! ## What a list is made of -/

/-- The value the selected part of an item is written as, and what is left to follow. -/
private def selectedOf (file : File) : Nat → Value → String → List Name → Value × String × List Name
  | fuel + 1, .parts fields position, type, part :: rest =>
    match written fields (file.partTypes type) part.text with
    | some (v, t) => selectedOf file fuel v t rest
    | none => (.parts fields position, type, part :: rest)
  | _, value, type, selected => (value, type, selected)

private theorem selectedOf_sound {file : File} {env : Env} : ∀ fuel {value : Value} {type : String} {selected : List Name} {q : Result},
    SourceEvaluates file true env value type q →
      ∃ r, SourceEvaluates file true env (selectedOf file fuel value type selected).1 (selectedOf file fuel value type selected).2.1 r ∧
        q.project selected = r.project (selectedOf file fuel value type selected).2.2
  | 0, _, _, _, q, ev => ⟨q, by simpa [selectedOf] using ev, by simp [selectedOf]⟩
  | fuel + 1, value, type, selected, q, ev => by
    unfold selectedOf
    split
    · rename_i fields position part rest same
      cases same
      split
      · rename_i v t found
        cases ev with
        | parts evaluated =>
          obtain ⟨r, lookup, run⟩ := written_sound found evaluated
          obtain ⟨s, final, same⟩ := selectedOf_sound fuel (selected := rest) run
          exact ⟨s, final, by simpa [Result.project, lookup] using same⟩
      · exact ⟨q, ev, rfl⟩
    · exact ⟨q, ev, rfl⟩

/-- Each name in scope, as itself. -/
private def here (scope : List String) : Names := scope.map fun name => (name, .input name [])

/-- The names after one is given a value of which nothing is known. No other leads to it. -/
private def fresh (name : String) (names : Names) : Names :=
  (name, .input name []) :: names.filter fun known => known.1 != name && !known.2.inputs.contains name

/-- The names after a local is given a value: it leads where that value does, or to itself. -/
private def after (file : File) (names : Names) (name type : String) (value : Value) : Names :=
  match (names.bind file name type value).find? (·.1 == name) with
  | some (_, operand) => if operand.inputs.contains name then fresh name names else (name, operand) :: (fresh name names).tail
  | none => fresh name names

private def Bound (scope : List String) (env : Env) : Prop := ∀ name ∈ scope, ∃ q, env.lookup name = some q

private theorem here_hold {file : File} {scope : List String} {env : Env} (nsd : NoStoredDefinedOps file) (bound : Bound scope env)
    (v : Result) : (here scope).Hold file env env v := by
  refine ⟨nsd, fun name operand member => ?_⟩
  obtain ⟨other, member, eq⟩ := List.mem_map.mp member
  cases eq
  obtain ⟨q, seen⟩ := bound name ‹name ∈ scope›
  exact ⟨q, seen, by simp [Operand.result, seen, named, Result.project]⟩

private theorem result_agree {file : File} {a b : Env} {v : Result} {o : Operand} (same : Agree o.inputs a b) :
    o.result file a v = o.result file b v := by
  cases o with
  | item | is => rfl
  | input name parts => simp [Operand.result, same name (by simp [Operand.inputs])]
  | call fn args parts =>
    have all : ∀ {as : List Arg}, Agree (argReads as) a b → Arg.results a v as = Arg.results b v as := by
      intro as
      induction as with
      | nil => intro _; rfl
      | cons first rest ih =>
        intro same
        simp only [argReads, List.flatMap_cons] at same
        have here : first.result a v = first.result b v := by
          cases first with
          | item | number => rfl
          | input name parts => simp [Arg.result, same.left name (by simp)]
        simp only [Arg.results, here, ih same.right]
    simp only [Operand.result, all same]

private theorem key_agree {file : File} {a b : Env} {v : Result} {o : Operand} (same : Agree o.inputs a b) :
    o.key file a v = o.key file b v := by
  cases o with
  | is => rfl
  | item | input | call => simp only [Operand.key, result_agree same]

private theorem agree_bind {names : List String} {env : Env} {name : String} {q : Result} (free : name ∉ names) :
    Agree names env ((name, q) :: env) := by
  intro other read
  have other : other ≠ name := by rintro rfl; exact free read
  simp [List.lookup_cons, beq_eq_false_iff_ne.mpr other]

private theorem fresh_hold {file : File} {names : Names} {env : Env} {name : String} {q v : Result} (held : names.Hold file env env v) :
    (fresh name names).Hold file ((name, q) :: env) ((name, q) :: env) v := by
  refine ⟨held.1, fun other operand member => ?_⟩
  rcases List.mem_cons.mp member with eq | old
  · cases eq
    exact ⟨q, by simp, by simp [Operand.result, named, Result.project]⟩
  · obtain ⟨old, free⟩ := List.mem_filter.mp old
    simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at free
    obtain ⟨p, seen, result⟩ := held.2 other operand old
    exact ⟨p, by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr free.1] using seen, (result_agree (agree_bind free.2)).symm.trans result⟩

private theorem after_hold {file : File} {names : Names} {env : Env} {name type : String} {value : Value} {q v : Result}
    (held : names.Hold file env env v) (ev : SourceEvaluates file true env value type q) :
    (after file names name type value).Hold file ((name, q) :: env) ((name, q) :: env) v := by
  unfold after
  split
  · rename_i other operand found
    split
    · exact fresh_hold held
    · rename_i free
      have same : other = name := by simpa using List.find?_some found
      subst same
      obtain ⟨p, seen, result⟩ := (held.bind ev).2 _ _ (List.mem_of_find?_eq_some found)
      refine ⟨held.1, fun given operand' member => ?_⟩
      rcases List.mem_cons.mp member with eq | old
      · cases eq
        exact ⟨p, seen, (result_agree (agree_bind (by simpa using free))).symm.trans result⟩
      · exact (fresh_hold held).2 _ _ (List.mem_of_mem_tail old)
  · exact fresh_hold held

/-- How deep a record written for an item is read. -/
private def depth : Nat := 64

/-- Whether an item written here has the comparison, where the condition is about it. -/
private def meets (file : File) (claims : Relations.ClaimCheck) (facts : BindingFacts) (goal : Goal) (ctx : Context)
    (scope : List String) (names : Names) (known : Ways) (type : String) (value : Value) : Bool :=
  let part := partOf file names depth value type
  match placeCond part goal.given, placeRight part goal.right with
  | some cond, some right =>
    let chosen := selectedOf file depth value type goal.selected
    let placed : Goal := ⟨none, chosen.2.2, goal.comparison, right, cond⟩
    placed.reads.all scope.contains &&
      EveryItem.covers file claims facts placed [] chosen.2.1 (bodyDepth [] chosen.1) ctx names known [] chosen.1
  | _, _ => false

/-- What branches said that does not read a name given a new value. -/
private def forget (name : String) (known : Ways) : Ways :=
  known.map (·.filter fun fact => !(Cond.atom fact.atom).inputs.contains name)

/-- The comparison a guarantee makes of each item of the list a function returns. It is one about
no other list, with the item as what is compared. -/
def goalFor (file : File) (f : FnDecl) (claim : Claim) : Option Goal :=
  match claim.each, claim.holds with
  | some ⟨each, .path root []⟩, .compare (.path subject selected) comparison side =>
    match file.listItem? f.result.text with
    | none => none
    | some type =>
      match EveryItem.givenFor file f each.text type claim.given, EveryItem.rightFor file f each.text type side with
      | some cond, some right =>
        if root.text == "result" && subject.text == each.text && each.text != "result" &&
            (followParts file type selected).any (intBacked file) &&
            (cond.inputs ++ right.inputs).all (fun name => (f.params.find? (·.name.text == name)).isSome) then
          some ⟨none, selected, comparison, right, cond⟩
        else none
      | _, _ => none
  | _, _ => none

/-- Whether every item of the list the steps return has the comparison. `kept` holds the names
of lists that have it. -/
private def gathers (file : File) (claims : Relations.ClaimCheck) (facts : BindingFacts) (goal : Goal) :
    Nat → Context → List String → Names → List String → Ways → String → List Step → Value → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | fuel + 1, ctx, scope, names, kept, known, type, .bind n t v :: rest, ret =>
    !goal.reads.contains n.text &&
      gathers file claims facts goal fuel (ctx.bind file facts n t v) (n.text :: scope) (after file names n.text t.text v)
        ((if gathers file claims facts goal fuel ctx scope names kept known t.text [] v then [n.text] else []) ++ kept.filter (· != n.text))
        (forget n.text known) type rest ret
  | fuel + 1, ctx, scope, names, kept, known, type, [], ret =>
    match ret with
    | .list items _ => items.all (meets file claims facts goal ctx scope names known ((file.listItem? type).getD ""))
    | .listAppend target item _ receiver =>
      gathers file claims facts goal fuel ctx scope names kept known receiver [] target &&
        meets file claims facts goal ctx scope names known ((file.listItem? receiver).getD "") item
    | .path name [] => (choiceOf? file type name.text).isNone && kept.contains name.text
    | .ifValue op left right operandType yes no _ =>
      gathers file claims facts goal fuel (ctx.refine file operandType op.op true left right) scope names kept
          ((branchWays file names 64 op.op operandType left right true).both known) type (yes.steps.getD []) yes.result &&
        gathers file claims facts goal fuel (ctx.refine file operandType op.op false left right) scope names kept
          ((branchWays file names 64 op.op operandType left right false).both known) type (no.steps.getD []) no.result
    | .matchValue subject [] arms _ =>
      arms.all fun arm => gathers file claims facts goal fuel ctx scope names kept
        (Ways.both [armFact names subject.text arm.tag.text] known) type (arm.steps.getD []) arm.result
    | .forValue item _ collectionType acc initial body _ =>
      !goal.reads.contains item.text && !goal.reads.contains acc.text &&
        gathers file claims facts goal fuel ctx scope names kept known type [] initial &&
        gathers file claims facts goal fuel
          ((ctx.bindUnknown item.text ((file.iterationItem? collectionType).getD "")).bindUnknown acc.text type)
          (acc.text :: item.text :: scope) (fresh acc.text (fresh item.text names)) (acc.text :: (kept.filter (· != item.text)).filter (· != acc.text))
          (forget acc.text (forget item.text known)) type (body.steps.getD []) body.result
    | value =>
      match Relations.callParts value with
      | none => false
      | some (key, args) =>
        match file.fnNamed? key with
        | none => false
        | some g =>
          Relations.callReady file claims ctx.scope ctx.records ctx.assumptions key args g &&
            g.claims.any fun c => (goalFor file g c).any fun inner =>
              goal.fromCallee file goal.inputNames [[]] g.params (Relations.callTypes g value) args inner && claims g c
  | _, _, _, _, _, _, _, _, _ => false

private def provesGathered (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (c : Claim) : Bool :=
  (goalFor file f c).any fun goal =>
    gathers file claims (Relations.bindingFacts file claims) goal (bodyDepth f.steps f.returnValue)
      (RelationalReturns.inputs file f) (f.params.map (·.name.text)) (here (f.params.map (·.name.text))) [] [[]] f.result.text f.steps f.returnValue

/-! ## What the proof gives -/

/-- What a called function guarantees of every item it returns holds of the list a call to it
returns, where the guarantee compares numbers. -/
def CalleeReturns (file : File) (claims : Relations.ClaimCheck) : Prop :=
  ∀ {scope records assumptions key args g env types rs r c goal items},
    GuardModels (records : RecordScope).guards env → file.fnNamed? key = some g →
    Relations.callReady file claims scope records assumptions key args g = true →
    SourceEvaluatesArgs file true env args types rs →
    SourceEvaluatesBody file true (bindParams g.params rs) g.steps g.returnValue g.result.text r →
    c ∈ g.claims → claims g c = true → goalFor file g c = some goal → r = .list items →
    ∀ v ∈ items, goal.Numbers (bindParams g.params rs) [v] → goal.given.value file (bindParams g.params rs) v = true →
      goal.Covers file (bindParams g.params rs) v v

/-- An item has the comparison where the guarantee is about it and its right side is a number. -/
private def Met (file : File) (goal : Goal) (inputs : Env) (v : Result) : Prop :=
  (∃ y, goal.right.Gives file inputs v y) → goal.given.value file inputs v = true → goal.Covers file inputs v v

private def AllMet (file : File) (goal : Goal) (inputs : Env) (r : Result) : Prop :=
  ∀ items, r = .list items → ∀ v ∈ items, Met file goal inputs v

private theorem agree {names : List String} {inputs env : Env} (same : Unchanged names inputs env) : Agree names inputs env := by
  intro name member
  obtain ⟨q, seen, original⟩ := same name member
  rw [seen, original]

private theorem meets_sound {file : File} {claims : Relations.ClaimCheck} {facts : BindingFacts} (nsd : NoStoredDefinedOps file)
    (helpers : BindingModels file facts) (comparisons : Relations.CalleeComparisons file claims)
    (callees : EveryItem.CalleeItems file claims) {goal : Goal} {inputs env : Env} {ctx : Context} {scope : List String} {names : Names}
    {known : Ways} {type : String} {value : Value} {v : Result} (models : ctx.Models env) (same : Unchanged goal.reads inputs env)
    (bound : Bound scope env) (held : ∀ v, names.Hold file env env v) (said : ∀ v, known.Hold file env v)
    (ok : meets file claims facts goal ctx scope names known type value = true) (ev : SourceEvaluates file true env value type v) :
    Met file goal inputs v := by
  intro number owed
  unfold meets at ok
  dsimp only at ok
  split at ok <;> try contradiction
  rename_i cond right placedCond placedSide
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_eq_mem, decide_eq_true_eq] at ok
  obtain ⟨inScope, ok⟩ := ok
  have stands : ∀ p o, partOf file names depth value type p = some o → Is file env v o (v.project (named p)) :=
    fun _ _ found => partOf_sound (held v) _ found ev
  have same := agree same
  have sides := placeRight_sound stands same.right placedSide
  obtain ⟨y, number⟩ := number
  have placedNumber := (sides y).mp number
  obtain ⟨r, run, selected⟩ := selectedOf_sound depth (selected := goal.selected) ev
  have here : Unchanged (Goal.reads ⟨none, (selectedOf file depth value type goal.selected).2.2, goal.comparison, right, cond⟩) env env := by
    intro name member
    obtain ⟨q, seen⟩ := bound name (inScope name member)
    exact ⟨q, seen, seen⟩
  obtain ⟨x, z, part, gives, compared⟩ := EveryItem.covers_sound (items := [v]) nsd helpers comparisons callees _ models
    (by rintro _ _ is; cases is)
    ⟨fun w member field side => by
        cases List.mem_singleton.mp member
        dsimp only at side
        exact ⟨y, by simpa [side, Right.Gives] using placedNumber⟩,
      fun name parts side => by
        dsimp only at side
        exact ⟨y, by simpa [side, Right.Gives] using placedNumber⟩⟩
    (fun w member fn want side g rs q named body given' => by
        cases List.mem_singleton.mp member
        dsimp only at side
        rw [side] at placedNumber
        obtain ⟨g', rs', named', given'', body'⟩ := placedNumber
        rw [named] at named'
        cases named'
        cases AllGive.same given' given''
        exact ⟨y, body_deterministic nsd body body'⟩)
    here (by intro _ _ member; cases member) (fun w member => by cases List.mem_singleton.mp member; exact held v)
    (fun w _ => said w) ok (.ret run) v (List.mem_singleton_self v)
    ((placeCond_sound stands same.left placedCond).symm.trans owed)
  exact ⟨x, z, selected.trans part, (sides z).mpr gives, compared⟩

private theorem forget_hold {file : File} {env : Env} {known : Ways} {name : String} {q : Result} (said : ∀ v, known.Hold file env v) :
    ∀ v, (forget name known).Hold file ((name, q) :: env) v := by
  intro v
  obtain ⟨facts, member, holds⟩ := said v
  refine ⟨_, List.mem_map.mpr ⟨facts, member, rfl⟩, fun fact kept => ?_⟩
  obtain ⟨old, free⟩ := List.mem_filter.mp kept
  have same : Agree (Cond.atom fact.atom).inputs env ((name, q) :: env) := agree_bind (by simpa using free)
  have value : fact.atom.value file env v = fact.atom.value file ((name, q) :: env) v := by
    simp only [Atom.value, key_agree same.left, key_agree same.right]
  exact value.symm.trans (holds fact old)

private theorem unchangedBind {names : List String} {inputs env : Env} {name : String} {q : Result}
    (same : Unchanged names inputs env) (free : name ∉ names) : Unchanged names inputs ((name, q) :: env) := by
  intro other member
  obtain ⟨p, seen, original⟩ := same other member
  have apart : other ≠ name := by rintro rfl; exact free member
  exact ⟨p, by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr apart] using seen, original⟩

private theorem Bound.bind {scope : List String} {env : Env} {name : String} {q : Result} (bound : Bound scope env) :
    Bound (name :: scope) ((name, q) :: env) := by
  intro other member
  by_cases same : other = name
  · exact ⟨q, by simp [same]⟩
  · obtain ⟨p, seen⟩ := bound other ((List.mem_cons.mp member).resolve_left same)
    exact ⟨p, by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr same] using seen⟩

/-- Each of the names holds a list whose items have the comparison. -/
private def Kept (file : File) (goal : Goal) (inputs env : Env) (kept : List String) : Prop :=
  ∀ name ∈ kept, ∃ q, env.lookup name = some q ∧ AllMet file goal inputs q

private theorem Kept.bind {file : File} {goal : Goal} {inputs env : Env} {kept : List String} {name : String} {q : Result}
    (has : Kept file goal inputs env kept) : Kept file goal inputs ((name, q) :: env) (kept.filter (· != name)) := by
  intro other member
  obtain ⟨member, apart⟩ := List.mem_filter.mp member
  obtain ⟨p, seen, met⟩ := has other member
  exact ⟨p, by simpa [List.lookup_cons, beq_eq_false_iff_ne.mpr (bne_iff_ne.mp apart)] using seen, met⟩

private theorem items_sound {file : File} {env : Env} {type : String} {holds : Result → Prop} {check : Value → Bool}
    (item : ∀ {value v}, check value = true → SourceEvaluates file true env value type v → holds v) :
    ∀ {values : List Value} {rs : List Result}, values.all check = true → SourceEvaluatesItems file true env values type rs →
      ∀ v ∈ rs, holds v
  | [], _, _, .nil, _, member => by cases member
  | _ :: _, _, ok, .cons first rest, v, member => by
    simp only [List.all_cons, Bool.and_eq_true] at ok
    rcases List.mem_cons.mp member with rfl | member
    · exact item ok.1 first
    · exact items_sound item ok.2 rest v member

private theorem gathers_sound {file : File} {claims : Relations.ClaimCheck} {facts : BindingFacts} (nsd : NoStoredDefinedOps file)
    (helpers : BindingModels file facts) (comparisons : Relations.CalleeComparisons file claims)
    (callees : EveryItem.CalleeItems file claims) (returns : CalleeReturns file claims) {goal : Goal} (alone : goal.over = none)
    {inputs : Env} : ∀ fuel {ctx : Context} {env : Env} {scope : List String} {names : Names} {kept : List String} {known : Ways} {type : String} {steps : List Step}
      {ret : Value} {r : Result}, ctx.Models env → Unchanged goal.reads inputs env → Bound scope env → (∀ v, names.Hold file env env v) → Kept file goal inputs env kept →
      (∀ v, known.Hold file env v) → gathers file claims facts goal fuel ctx scope names kept known type steps ret = true →
      SourceEvaluatesBody file true env steps ret type r → AllMet file goal inputs r
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ok, _ => by simp [gathers] at ok
  | fuel + 1, ctx, env, scope, names, kept, known, type, steps, ret, r, models, same, bound, held, has, said, ok, run => by
    have again := @gathers_sound file claims facts nsd helpers comparisons callees returns goal alone inputs fuel
    cases steps with
    | cons step rest =>
      cases step <;> simp only [gathers, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at ok <;>
        try contradiction
      rename_i n t value
      cases run with
      | bind evaluated body =>
        rename_i a
        refine again (models.bind helpers evaluated) (unchangedBind same ok.1) bound.bind (fun v => after_hold (held v) evaluated) ?_ (forget_hold said) ok.2 body
        intro name member
        rcases List.mem_append.mp member with added | old
        · split at added
          · rename_i proved
            cases List.mem_singleton.mp added
            exact ⟨a, by simp, again models same bound held has said proved (.ret evaluated)⟩
          · cases added
        · exact has.bind name old
    | nil =>
      cases run with
      | ret ev =>
      simp only [gathers] at ok
      split at ok
      · cases ev with
        | list evaluated =>
          intro items is v member
          cases is
          exact items_sound (fun ok ev => meets_sound nsd helpers comparisons callees models same bound held said ok ev) ok evaluated v member
      · simp only [Bool.and_eq_true] at ok
        cases ev with
        | listAppend typed target last =>
          intro items is v member
          cases is
          rcases List.mem_append.mp member with old | new
          · exact again models same bound held has said ok.1 (.ret target) _ rfl v old
          · cases List.mem_singleton.mp new
            exact meets_sound nsd helpers comparisons callees models same bound held said ok.2 (by simpa [typed] using last)
      · simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, List.contains_eq_mem, decide_eq_true_eq] at ok
        obtain ⟨q, seen, met⟩ := has _ ok.2
        cases ev with
        | tagAlone isTag => rw [ok.1] at isTag; contradiction
        | param _ actual projected _ =>
          rw [seen] at actual
          cases actual
          simp only [Result.project, Option.some.injEq] at projected
          exact projected ▸ met
        | value _ missing _ _ _ _ => rw [seen] at missing; contradiction
      · simp only [Bool.and_eq_true] at ok
        cases ev with
        | ifValue _ first second body =>
          dsimp only at body
          split at body
          · rename_i taken
            exact again (models.refine first second taken) same bound held has
              (fun v => (branchWays_sound (held v) _ first second taken).both (said v)) ok.1 body
          · rename_i skipped
            have skipped := Bool.eq_false_iff.mpr skipped
            exact again (models.refine first second skipped) same bound held has
              (fun v => (branchWays_sound (held v) _ first second skipped).both (said v)) ok.2 body
      · cases ev with
        | matchLocal _ subject found branch =>
          have tag := List.find?_some found
          simp only [beq_iff_eq] at tag
          exact again models same bound held has
            (fun v => Ways.Hold.both ⟨_, List.mem_singleton_self _, armFact_sound (held v) (tag ▸ subject)⟩ (said v))
            (List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some found)) branch
        | matchGlobal _ missing _ _ found branch =>
          exact again models same bound held has
            (fun v => Ways.Hold.both
              ⟨_, List.mem_singleton_self _, EachCondition.armFact_unread (held v) missing⟩ (said v))
            (List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some found)) branch
      · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at ok
        obtain ⟨⟨⟨freeItem, freeAcc⟩, starts⟩, turns⟩ := ok
        cases ev with
        | forValue _ evaluated cursor first fold =>
          refine fold.keeps (holds := AllMet file goal inputs) (fun {value state next} met turn => ?_)
            (again models same bound held has said starts (.ret first))
          refine again models.bindUnknown.bindUnknown (unchangedBind (unchangedBind same freeItem) freeAcc) bound.bind.bind
            (fun v => fresh_hold (fresh_hold (held v))) ?_
            (forget_hold (forget_hold said)) turns turn
          intro name member
          rcases List.mem_cons.mp member with rfl | old
          · exact ⟨state, by simp, met⟩
          · exact has.bind.bind name old
      · split at ok <;> try contradiction
        rename_i key args call
        split at ok <;> try contradiction
        rename_i g found
        simp only [Bool.and_eq_true, List.any_eq_true] at ok
        obtain ⟨ready, c, member, ok⟩ := ok
        cases isGoal : goalFor file g c with
        | none => simp [isGoal] at ok
        | some inner =>
        simp only [isGoal, Option.any_some, Bool.and_eq_true] at ok
        obtain ⟨rs, evaluated, body⟩ := Relations.call_runs call found ev
        intro items is v inside number owed
        obtain ⟨y, number⟩ := number
        exact EveryItem.fromCallee_sound (items := [v]) (fun w _ => goal.inputNames_hold nsd same w)
          (fun _ _ => ⟨[], by simp, by simp⟩) ok.1 (by rintro _ _ is; simp [alone] at is)
          ⟨fun w member field side => by
              cases List.mem_singleton.mp member
              exact ⟨y, by simpa [side, Right.Gives] using number⟩,
            fun name parts side => ⟨y, by simpa [side, Right.Gives] using number⟩⟩ same evaluated
          (fun _ numbers w member given' => by
            cases List.mem_singleton.mp member
            exact returns models.guards found ready evaluated body ‹c ∈ g.claims› ok.2 isGoal is v inside numbers given')
          v (List.mem_singleton_self v) owed

private theorem returnedItems {file : File} {type itemType : String} {r : Result} (element : file.listItem? type = some itemType)
    (shape : HasShape file r type) : ∃ items, r = .list items ∧ ∀ v ∈ items, HasShape file v itemType := by
  obtain ⟨decl, item, nonEmpty, named, body, rfl⟩ := File.listItem_some element
  cases shape with
  | list named' body' _ _ items =>
    rw [named] at named'
    cases named'
    rw [body] at body'
    cases body'
    exact ⟨_, rfl, EveryItem.shapeItem items⟩
  | range item =>
    obtain ⟨name, _, limits, unordered, mapItems⟩ := decl
    dsimp only at body
    subst body
    simp [File.rangeItem?, named] at item
  | number named' body' _ | decimal named' body' _ | text named' body' _ | parts named' body' _ | tag named' body' _ _ =>
    rw [named] at named'
    cases named'
    simp [body] at body'

private def erasureFor (file : File) (f : FnDecl) (claim : Claim) : Option KeyedErasure.Plan := do
  let none := claim.given | none
  let some ⟨each, .path root []⟩ := claim.each | none
  let .compare (.path subject [field]) .ne (.path needle []) := claim.holds | none
  let .forValue _ (.path input []) _ _ _ _ _ := f.returnValue | none
  let element ← file.listItem? f.result.text
  let inputParam ← f.params.find? (·.name.text == input.text)
  if root.text == "result" && each.text == subject.text && each.text != needle.text &&
      needle.text != "result" && inputParam.type.text == f.result.text &&
      (OrderingClaim.inputType file f.params needle []).any (intBacked file) &&
      (followParts file element [field]).any (intBacked file) &&
      KeyedErasure.checks file f ⟨input, needle, field⟩
  then some ⟨input, needle, field⟩ else none

def proves (file : File) (claims : Relations.ClaimCheck) (f : FnDecl) (c : Claim) : Bool :=
  provesGathered file claims f c || (erasureFor file f c).isSome

private theorem erasureFor_sound {file : File} {f : FnDecl} {c : Claim} {args : List Result}
    {r : Result} (listOK : ListOK file) (checked : (erasureFor file f c).isSome)
    (shapes : ShapeArgs file args f.params) (shape : HasShape file r f.result.text)
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∃ (each root : Name) (items : List Result),
      c.each = some ⟨each, .path root []⟩ ∧ root.text = "result" ∧ r = .list items ∧
      ∀ v ∈ items, expressionTrue file ((each.text, v) :: ("result", r) :: bindParams f.params args) c = true := by
  unfold erasureFor at checked
  split at checked <;> try contradiction
  rename_i given
  split at checked <;> try contradiction
  rename_i each root eachClause
  split at checked <;> try contradiction
  rename_i subject field needle comparison
  split at checked <;> try contradiction
  rename_i row input listType acc initial body pos functionBody
  simp only [Option.bind_eq_bind, Option.isSome_bind] at checked
  cases listed : file.listItem? f.result.text <;> simp [listed] at checked
  rename_i element
  cases named : f.params.find? (·.name.text == input.text) <;> simp [named] at checked
  rename_i parameter
  obtain ⟨⟨⟨⟨⟨⟨⟨resultName, subjectName⟩, binderApart⟩, needleApart⟩, parameterType⟩,
    numberType⟩, fieldType⟩, filter⟩ := checked
  obtain ⟨rowsValue, rowsBound, rowsShape⟩ := shapedParameter shapes named
  obtain ⟨rows, rfl, _⟩ := returnedItems listed (parameterType ▸ rowsShape)
  obtain ⟨keyValue, key, keyBound, keyProjected⟩ := OrderingClaim.inputNumber listOK shapes numberType
  simp only [Result.project, Option.some.injEq] at keyProjected
  subst keyValue
  obtain ⟨kept, returned, _, fresh⟩ := KeyedErasure.checks_excludes_int filter rowsBound keyBound run
  obtain ⟨items, itemsEq, members⟩ := returnedItems listed shape
  rw [itemsEq] at returned
  cases returned
  refine ⟨each, root, kept, eachClause, resultName, itemsEq, ?_⟩
  intro v member
  obtain ⟨value, read⟩ := EveryItem.resultNumber listOK fieldType (members v member)
  have different := fresh v member
  change v.project [field] ≠ some (.number key) at different
  rw [read] at different
  simp only [ne_eq, Option.some.injEq, Result.number.injEq] at different
  simp [expressionTrue, given, comparison, conditionValue, claimValue, ← subjectName,
    List.lookup_cons, beq_eq_false_iff_ne.mpr (Ne.symm binderApart),
    beq_eq_false_iff_ne.mpr needleApart, keyBound, read, Result.project, ClaimValue.ofResult,
    compareClaim, different]

/-- A proved guarantee about the returned list holds for every item. -/
theorem proves_sound {file : File} {claims : Relations.ClaimCheck} {f : FnDecl} {c : Claim} {args : List Result}
    {r : Result} (listOK : ListOK file) (nsd : NoStoredDefinedOps file)
    (helpers : BindingModels file (Relations.bindingFacts file claims))
    (comparisons : Relations.CalleeComparisons file claims) (callees : EveryItem.CalleeItems file claims)
    (returns : CalleeReturns file claims) (answers : EveryItem.Answers file f c args r)
    (checked : proves file claims f c = true) (shapes : ShapeArgs file args f.params) (shape : HasShape file r f.result.text)
    (models : (RelationalReturns.inputs file f).Models (bindParams f.params args))
    (run : SourceEvaluatesBody file true (bindParams f.params args) f.steps f.returnValue f.result.text r) :
    ∃ (each root : Name) (items : List Result),
      c.each = some ⟨each, .path root []⟩ ∧ root.text = "result" ∧ r = .list items ∧
      ∀ v ∈ items, expressionTrue file ((each.text, v) :: ("result", r) :: bindParams f.params args) c = true := by
  by_cases erasure : (erasureFor file f c).isSome
  · exact erasureFor_sound listOK erasure shapes shape run
  have checked : provesGathered file claims f c = true := by
    simpa [proves, erasure] using checked
  unfold provesGathered at checked
  cases isGoal : goalFor file f c with
  | none => simp [isGoal] at checked
  | some goal =>
  simp only [isGoal, Option.any_some] at checked
  unfold goalFor at isGoal
  split at isGoal <;> try contradiction
  rename_i each root subject selected comparison side about holds
  split at isGoal <;> try contradiction
  rename_i type element
  split at isGoal <;> try contradiction
  rename_i cond right conditions sided
  split at isGoal <;> try contradiction
  rename_i eligible
  cases isGoal
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, List.all_eq_true] at eligible
  obtain ⟨⟨⟨⟨isResult, isEach⟩, notResult⟩, typed⟩, bound⟩ := eligible
  obtain ⟨items, rfl, itemShape⟩ := returnedItems element shape
  have same : Unchanged (Goal.reads ⟨none, selected, comparison, right, cond⟩) (bindParams f.params args) (bindParams f.params args) := by
    intro name member
    obtain ⟨param, found⟩ := Option.isSome_iff_exists.mp (bound name member)
    obtain ⟨q, seen, _⟩ := shapedParameter shapes found
    exact ⟨q, seen, seen⟩
  have scope : Bound (f.params.map (·.name.text)) (bindParams f.params args) := by
    intro name member
    obtain ⟨param, declared, rfl⟩ := List.mem_map.mp member
    obtain ⟨found, is⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome (p := (·.name.text == param.name.text)) |>.mpr ⟨param, declared, beq_self_eq_true _⟩)
    obtain ⟨q, seen, _⟩ := shapedParameter shapes is
    exact ⟨q, seen⟩
  have met := gathers_sound nsd helpers comparisons callees returns rfl _ models same scope (here_hold nsd scope) (by intro _ member; cases member)
    (fun _ => ⟨[], by simp, by simp⟩) checked run items rfl
  refine ⟨each, root, items, about, isResult, rfl, fun v member => ?_⟩
  have within : ((("result", Result.list items) :: bindParams f.params args).lookup root.text).bind (·.project []) =
      some (.list items) := by simp [isResult, Result.project]
  obtain ⟨x, number⟩ := EveryItem.resultNumber listOK typed (itemShape v member)
  obtain ⟨y, gives, value⟩ := EveryItem.rightFor_sound (.each f each.text args (.list items) v) listOK shapes sided (itemShape v member)
    (by rintro fn xs rfl; exact (answers.2 _ _ fn xs holds).2 each root [] items about within v member)
  exact EveryItem.claim_holds (goal := ⟨none, selected, comparison, right, cond⟩) (.each f each.text args (.list items) v) listOK nsd
    shapes (itemShape v member) holds conditions (by simp [isEach]) number gives value
    (fun condition when => (answers.1 condition when).2 each root [] items about within v member) (met v member ⟨y, gives⟩)

end Buttermilk.Verification.ReturnedItems
