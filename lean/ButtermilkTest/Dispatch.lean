import Buttermilk.Dispatch
open Buttermilk Buttermilk.IR

example (p : Program) (env : List (String × Result)) (name ty : String)
    (missing : p.functions.find? (·.name == name) = none) (r : Result) :
    ¬ EvalIR p env (.apply name [] ty) r := by
  rw [apply_iff]
  simp [missing]

example (p : Program) (env : List (String × Result)) (answers : List Answer)
    (name ty : String) (pos : At) (ret : Expr) (calls : List Call) (r : Result) :
    ¬ RunsBodyIR p answers ret env
      [.select name ty pos (.tag ty "missing" []) []] calls r := by
  rw [runsSelect_iff (.tag .nil)]
  simp
