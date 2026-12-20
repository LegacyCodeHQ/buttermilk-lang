import Buttermilk.TypeScriptIntAddition

open Buttermilk Buttermilk.TypeScriptIntAddition

private def program : IR.Program :=
  { source := "counter.bm"
    types := [{ name := "Counter", builtin := false, at_ := none, body := .stored "int" }]
    operations := [], contracts := [], values := [], functions := [] }

private def add (a b : Int) : IR.Expr :=
  .call "Counter" .plus .primitive (.number a "Counter") (.number b "Counter")

example : NumberAdds 2147483646 1 2147483647 :=
  (primitive_add_preserved (p := program) (type := "Counter") rfl
    (by decide) (by decide) (by decide) IR.EvalIR.number IR.EvalIR.number).mp
    (show IR.EvalIR program [] (add 2147483646 1) (.number 2147483647) from
      .primitive .number .number rfl)

example : NumberAdds (-2147483647) (-1) (-2147483648) :=
  (number_adds_iff (by decide) (by decide) (by decide)).mpr rfl

example : NumberAdds 2147483647 (-2147483647) 0 :=
  (number_adds_iff (by decide) (by decide) (by decide)).mpr rfl

example : ¬ InSignedInt (2147483647 + 1) := by decide
