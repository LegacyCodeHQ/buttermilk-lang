import Buttermilk.Projection

namespace Buttermilk.IR

private def key (s : String) : Name := ⟨s, ⟨1, 1⟩⟩
private def route := [key "setup", key "paths", key "first"]

example (f : File) (p : Program) (env : List (String × Result)) (e : Expr)
    (h : EvalIR p env e (.tag "ready" [("setup", .parts [("paths", .list [.text "repo"])])])) :
    EvalIR p env (lowerParts f e "Reply" route) (.text "repo") :=
  (lowerParts_iff f route "Reply" h).mpr rfl

example (f : File) (p : Program) (env : List (String × Result)) (e : Expr) (r : Result)
    (h : EvalIR p env e (.tag "ready" [("setup", .parts [("paths", .list [])])])) :
    ¬ EvalIR p env (lowerParts f e "Reply" route) r := by
  rw [lowerParts_iff f route "Reply" h]
  exact nofun

example (f : File) (p : Program) (env : List (String × Result)) (e : Expr) (r : Result)
    (h : EvalIR p env e (.parts [])) :
    ¬ EvalIR p env (lowerParts f e "Setup" [key "missing"]) r := by
  rw [lowerParts_iff f _ "Setup" h]
  exact nofun

end Buttermilk.IR
