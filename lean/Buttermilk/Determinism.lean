import Buttermilk.IR

/-!
# Evaluation is deterministic

A value, in an environment and at a type, evaluates to at most one result
(notebook: reference/verification, Contracts as expressions). So a result the
evaluator computes is the only one the program can have, and checking a claim on
it checks the claim for the program.

The one rule pair the shapes of values do not tell apart, a primitive operation
and an operation a type defines, never meet in a valid file: a type with a
defined operation is not stored as a primitive. The theorems take that as a
hypothesis.
-/

namespace Buttermilk

/-- No type both is stored as a primitive and defines an operation. -/
def NoStoredDefinedOps (file : File) : Prop :=
  ∀ type op x t r, file.definedOp? type op = some x → file.typeNamed? type = some t → t.body ≠ .stored r

private theorem lookup_some_none {env : List (String × Result)} {k : String} {r : Result}
    (h1 : env.lookup k = some r) (h2 : env.lookup k = none) : False := by
  rw [h1] at h2; cases h2

mutual
theorem evaluates_deterministic {file : File} {withMatch : Bool} (nsd : NoStoredDefinedOps file) :
    ∀ {env : List (String × Result)} {v : Value} {type : String} {r₁ r₂ : Result},
    SourceEvaluates file withMatch env v type r₁ → SourceEvaluates file withMatch env v type r₂ → r₁ = r₂
  | _, _, _, _, _, .number, h₂ => by cases h₂; rfl
  | _, _, _, _, _, .decimal, h₂ => by cases h₂; rfl
  | _, _, _, _, _, .text, h₂ => by cases h₂; rfl
  | _, _, _, _, _, .parts f₁, h₂ => by
    cases h₂ with
    | parts f₂ => rw [fields_deterministic nsd f₁ f₂]
  | _, _, _, _, _, .tag f₁, h₂ => by
    cases h₂ with
    | tag f₂ => rw [fields_deterministic nsd f₁ f₂]
  | _, _, _, _, _, .tagAlone c₁, h₂ => by
    cases h₂ with
    | tagAlone => rfl
    | param cond => rw [cond rfl] at c₁; cases c₁
    | value cond => rw [cond rfl] at c₁; cases c₁
  | _, _, _, _, _, .param cond₁ l₁ p₁ _, h₂ => by
    cases h₂ with
    | tagAlone c₂ => rw [cond₁ rfl] at c₂; cases c₂
    | param _ l₂ p₂ =>
      rw [l₁] at l₂; cases l₂
      rw [p₁] at p₂; cases p₂; rfl
    | value _ l₂ => exact (lookup_some_none l₁ l₂).elim
  | _, _, _, _, _, .value cond₁ l₁ f₁ e₁ p₁ _, h₂ => by
    cases h₂ with
    | tagAlone c₂ => rw [cond₁ rfl] at c₂; cases c₂
    | param _ l₂ => exact (lookup_some_none l₂ l₁).elim
    | value _ _ f₂ e₂ p₂ =>
      rw [f₁] at f₂; cases f₂
      rw [evaluates_deterministic nsd e₁ e₂] at p₁
      rw [p₁] at p₂; cases p₂; rfl
  | _, _, _, _, _, .primitive t₁ b₁ l₁ r₁ _, h₂ => by
    cases h₂ with
    | primitive t₂ b₂ l₂ r₂ =>
      have hl := evaluates_deterministic nsd l₁ l₂
      have hr := evaluates_deterministic nsd r₁ r₂
      cases hl; cases hr; rfl
    | defined d₂ => exact (nsd _ _ _ _ _ d₂ t₁ b₁).elim
    | unwrapped _ _ u₂ => rw [t₁] at u₂; cases u₂
  | _, _, _, _, _, .defined d₁ l₁ r₁ body₁, h₂ => by
    cases h₂ with
    | primitive t₂ b₂ => exact (nsd _ _ _ _ _ d₁ t₂ b₂).elim
    | defined d₂ l₂ r₂ body₂ =>
      rw [d₁] at d₂; cases d₂
      have hl := evaluates_deterministic nsd l₁ l₂
      have hr := evaluates_deterministic nsd r₁ r₂
      subst hl; subst hr
      exact evaluates_deterministic nsd body₁ body₂
    | unwrapped _ _ _ n₂ => rw [d₁] at n₂; cases n₂
  | _, _, _, _, _, .unwrapped _ _ u₁ n₁ l₁ r₁ _, h₂ => by
    cases h₂ with
    | primitive t₂ => rw [u₁] at t₂; cases t₂
    | defined d₂ => rw [n₁] at d₂; cases d₂
    | unwrapped _ _ _ _ l₂ r₂ =>
      have hl := evaluates_deterministic nsd l₁ l₂
      have hr := evaluates_deterministic nsd r₁ r₂
      cases hl; cases hr; rfl
  | _, _, _, _, _, .convert _ t₁ b₁ v₁ _, h₂ => by
    cases h₂ with
    | convert _ t₂ b₂ v₂ =>
      rw [t₁] at t₂; cases t₂
      rw [b₁] at b₂; cases b₂
      have hv := evaluates_deterministic nsd v₁ v₂
      cases hv; rfl
  | _, _, _, _, _, .range i₁ _ s₁ u₁, h₂ => by
    cases h₂ with
    | range i₂ _ s₂ u₂ =>
      rw [i₁] at i₂; cases i₂
      have hs := evaluates_deterministic nsd s₁ s₂
      have hu := evaluates_deterministic nsd u₁ u₂
      cases hs; cases hu; rfl
  | _, _, _, _, _, .list i₁, h₂ => by
    cases h₂ with
    | list i₂ => rw [items_deterministic nsd i₁ i₂]
  | _, _, _, _, _, .call f₁ a₁ b₁, h₂ => by
    cases h₂ with
    | call f₂ a₂ b₂ =>
      rw [f₁] at f₂; cases f₂
      have ha := args_deterministic nsd a₁ a₂
      subst ha
      exact body_deterministic nsd b₁ b₂
  | _, _, _, _, _, .listAppend i₁ t₁ x₁ _, h₂ => by
    cases h₂ with
    | listAppend i₂ t₂ x₂ _ =>
      rw [i₁] at i₂; cases i₂
      have ht := evaluates_deterministic nsd t₁ t₂
      have hx := evaluates_deterministic nsd x₁ x₂
      cases ht; cases hx; rfl
  | _, _, _, _, _, .method f₁ _ t₁ a₁ b₁, h₂ => by
    cases h₂ with
    | method f₂ _ t₂ a₂ b₂ =>
      rw [f₁] at f₂; cases f₂
      have ht := evaluates_deterministic nsd t₁ t₂
      have ha := args_deterministic nsd a₁ a₂
      subst ht; subst ha
      exact body_deterministic nsd b₁ b₂
  | _, _, _, _, _, .matchLocal _ l₁ a₁ b₁, h₂ => by
    cases h₂ with
    | matchLocal _ l₂ a₂ b₂ =>
      rw [l₁] at l₂; cases l₂
      rw [a₁] at a₂; cases a₂
      exact body_deterministic nsd b₁ b₂
    | matchGlobal _ l₂ => exact (lookup_some_none l₁ l₂).elim
  | _, _, _, _, _, .matchGlobal _ l₁ d₁ e₁ a₁ b₁, h₂ => by
    cases h₂ with
    | matchLocal _ l₂ => exact (lookup_some_none l₂ l₁).elim
    | matchGlobal _ _ d₂ e₂ a₂ b₂ =>
      rw [d₁] at d₂; cases d₂
      have he := evaluates_deterministic nsd e₁ e₂
      cases he
      rw [a₁] at a₂; cases a₂
      exact body_deterministic nsd b₁ b₂
  | _, _, _, _, _, .ifValue _ l₁ r₁ b₁, h₂ => by
    cases h₂ with
    | ifValue _ l₂ r₂ b₂ =>
      have hl := evaluates_deterministic nsd l₁ l₂
      have hr := evaluates_deterministic nsd r₁ r₂
      subst hl; subst hr
      exact body_deterministic nsd b₁ b₂
  | _, _, _, _, _, .forValue _ v₁ c₁ i₁ t₁, h₂ => by
    cases h₂ with
    | forValue _ v₂ c₂ i₂ t₂ =>
      have hv := evaluates_deterministic nsd v₁ v₂
      have hi := evaluates_deterministic nsd i₁ i₂
      subst hv; subst hi
      rw [c₁] at c₂; cases c₂
      exact for_deterministic nsd t₁ t₂
termination_by structural _ _ _ _ _ h₁ => h₁

theorem fields_deterministic {file : File} {withMatch : Bool} (nsd : NoStoredDefinedOps file) :
    ∀ {env : List (String × Result)} {fields : List (Name × Value)} {types : List String}
      {rs₁ rs₂ : List (String × Result)},
    SourceEvaluatesFields file withMatch env fields types rs₁ →
      SourceEvaluatesFields file withMatch env fields types rs₂ → rs₁ = rs₂
  | _, _, _, _, _, .nil, h₂ => by cases h₂; rfl
  | _, _, _, _, _, .cons e₁ f₁, h₂ => by
    cases h₂ with
    | cons e₂ f₂ =>
      rw [evaluates_deterministic nsd e₁ e₂, fields_deterministic nsd f₁ f₂]
termination_by structural _ _ _ _ _ h₁ => h₁

theorem args_deterministic {file : File} {withMatch : Bool} (nsd : NoStoredDefinedOps file) :
    ∀ {env : List (String × Result)} {values : List Value} {types : List String} {rs₁ rs₂ : List Result},
    SourceEvaluatesArgs file withMatch env values types rs₁ →
      SourceEvaluatesArgs file withMatch env values types rs₂ → rs₁ = rs₂
  | _, _, _, _, _, .nil, h₂ => by cases h₂; rfl
  | _, _, _, _, _, .cons e₁ a₁, h₂ => by
    cases h₂ with
    | cons e₂ a₂ =>
      rw [evaluates_deterministic nsd e₁ e₂, args_deterministic nsd a₁ a₂]
termination_by structural _ _ _ _ _ h₁ => h₁

theorem items_deterministic {file : File} {withMatch : Bool} (nsd : NoStoredDefinedOps file) :
    ∀ {env : List (String × Result)} {values : List Value} {type : String} {rs₁ rs₂ : List Result},
    SourceEvaluatesItems file withMatch env values type rs₁ →
      SourceEvaluatesItems file withMatch env values type rs₂ → rs₁ = rs₂
  | _, _, _, _, _, .nil, h₂ => by cases h₂; rfl
  | _, _, _, _, _, .cons e₁ i₁, h₂ => by
    cases h₂ with
    | cons e₂ i₂ =>
      rw [evaluates_deterministic nsd e₁ e₂, items_deterministic nsd i₁ i₂]
termination_by structural _ _ _ _ _ h₁ => h₁

theorem body_deterministic {file : File} {withMatch : Bool} (nsd : NoStoredDefinedOps file) :
    ∀ {env : List (String × Result)} {steps : List Step} {ret : Value} {type : String} {r₁ r₂ : Result},
    SourceEvaluatesBody file withMatch env steps ret type r₁ →
      SourceEvaluatesBody file withMatch env steps ret type r₂ → r₁ = r₂
  | _, _, _, _, _, _, .ret e₁, h₂ => by
    cases h₂ with
    | ret e₂ => exact evaluates_deterministic nsd e₁ e₂
  | _, _, _, _, _, _, .bind e₁ b₁, h₂ => by
    cases h₂ with
    | bind e₂ b₂ =>
      have he := evaluates_deterministic nsd e₁ e₂
      subst he
      exact body_deterministic nsd b₁ b₂
termination_by structural _ _ _ _ _ _ h₁ => h₁

theorem for_deterministic {file : File} {withMatch : Bool} (nsd : NoStoredDefinedOps file) :
    ∀ {env : List (String × Result)} {item accumulator : String} {body : ConditionalBranch Value}
      {type : String} {cursor : ForCursor} {state r₁ r₂ : Result},
    SourceEvaluatesFor file withMatch env item accumulator body type cursor state r₁ →
      SourceEvaluatesFor file withMatch env item accumulator body type cursor state r₂ → r₁ = r₂
  | _, _, _, _, _, _, _, _, _, .done e₁, h₂ => by
    cases h₂ with
    | done => rfl
    | next a₂ => rw [e₁] at a₂; cases a₂
  | _, _, _, _, _, _, _, _, _, .next a₁ b₁ t₁, h₂ => by
    cases h₂ with
    | done e₂ => rw [a₁] at e₂; cases e₂
    | next a₂ b₂ t₂ =>
      rw [a₁] at a₂; cases a₂
      have hb := body_deterministic nsd b₁ b₂
      subst hb
      exact for_deterministic nsd t₁ t₂
termination_by structural _ _ _ _ _ _ _ _ _ h₁ => h₁
end

/-- A valid file has no type both stored as a primitive and defining an operation. -/
theorem noStoredDefinedOps_of_valid {file : File} (hv : Valid file) : NoStoredDefinedOps file := by
  intro type op x t r defined named stored
  have notStored := IR.definedOp_not_stored file hv type op x defined
  simp only [IR.isStored, named] at notStored
  obtain ⟨tn, body, limits⟩ := t
  simp only at stored
  subst stored
  simp at notStored

/-- In a valid file, a value evaluates to at most one result. -/
theorem evaluates_deterministic_of_valid {file : File} {withMatch : Bool} (hv : Valid file)
    {env : List (String × Result)} {v : Value} {type : String} {r₁ r₂ : Result}
    (h₁ : SourceEvaluates file withMatch env v type r₁) (h₂ : SourceEvaluates file withMatch env v type r₂) :
    r₁ = r₂ :=
  evaluates_deterministic (noStoredDefinedOps_of_valid hv) h₁ h₂

/-- In a valid file, a body evaluates to at most one result. -/
theorem body_deterministic_of_valid {file : File} {withMatch : Bool} (hv : Valid file)
    {env : List (String × Result)} {steps : List Step} {ret : Value} {type : String} {r₁ r₂ : Result}
    (h₁ : SourceEvaluatesBody file withMatch env steps ret type r₁)
    (h₂ : SourceEvaluatesBody file withMatch env steps ret type r₂) : r₁ = r₂ :=
  body_deterministic (noStoredDefinedOps_of_valid hv) h₁ h₂

end Buttermilk
