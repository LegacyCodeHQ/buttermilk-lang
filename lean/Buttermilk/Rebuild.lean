import Buttermilk.Projection

namespace Buttermilk.IR

variable {p : Program} {env : List (String × Result)}

def replaceField (old : List (String × Result)) (key : String) (v : Result) :=
  old.map fun (k, r) => (k, if k = key then v else r)

/-- An update preserves every other lookup and never adds an absent field. -/
theorem lookup_replaceField (old : List (String × Result)) (key : String) (v : Result)
    (k : String) :
    (replaceField old key v).lookup k =
      if k = key then (old.lookup k).map (fun _ => v) else old.lookup k := by
  induction old with
  | nil => simp [replaceField]
  | cons pair rest ih =>
    obtain ⟨name, r⟩ := pair
    by_cases h : k = name
    · subst name; split <;> simp [replaceField, *]
    · simp [replaceField, List.lookup_cons, beq_eq_false_iff_ne.mpr h] at ih ⊢
      exact ih

/-- A lowered constructor returns exactly the supplied field results. -/
theorem rebuild_iff (file : File) (kind : String → RefKind)
    (names : List (String × String)) (fields : List (Name × Value))
    (pos : Position) (ty : String) (rs : List (String × Result))
    (run : EvalFieldsIR p env (lowerFields file kind names fields (file.partTypes ty)) rs)
    (out : Result) :
    EvalIR p env (lowerValue file kind names (.parts fields pos) ty) out ↔
      out = .parts rs := by
  rw [lowerValue]
  constructor
  · exact fun h => evalIR_det h (.parts run)
  · rintro rfl
    exact .parts run

/-- Checking each copied or replaced expression suffices for the entire update. -/
theorem rebuild_update {fields : List (String × Expr)} {old : List (String × Result)}
    (key : String) (v : Result) (ty : String)
    (names : fields.map Prod.fst = old.map Prod.fst)
    (each : ∀ k e r, (k, e) ∈ fields → (k, r) ∈ old →
      EvalIR p env e (if k = key then v else r)) :
    EvalIR p env (.parts ty fields) (.parts (replaceField old key v)) := by
  apply EvalIR.parts
  induction fields generalizing old with
  | nil =>
    cases old with
    | nil => exact .nil
    | cons => simp at names
  | cons pair rest ih =>
    obtain ⟨k, e⟩ := pair
    cases old with
    | nil => simp at names
    | cons x xs =>
      obtain ⟨j, r⟩ := x
      simp at names
      obtain ⟨rfl, same⟩ := names
      exact .cons (each k e r (by simp) (by simp))
        (ih same (fun a b c h g => each a b c (by simp [h]) (by simp [g])))

theorem lowerFields_names (file : File) (kind : String → RefKind)
    (names : List (String × String)) (fields : List (Name × Value)) (types : List String) :
    (lowerFields file kind names fields types).map Prod.fst = fields.map (·.1.text) := by
  induction fields generalizing types with
  | nil => rw [lowerFields]; rfl
  | cons x rest ih =>
    obtain ⟨n, e⟩ := x
    cases types <;> simp [lowerFields, ih]

end Buttermilk.IR
