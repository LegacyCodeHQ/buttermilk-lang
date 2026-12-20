import Buttermilk.IntAddition

open Buttermilk

private def program : IR.Program :=
  { source := "counter.bm"
    types := [{ name := "Counter", builtin := false, at_ := none, body := .stored "int" }]
    operations := [], contracts := [], values := [], functions := [] }

private def add (a b : Int) : IR.Expr :=
  .call "Counter" .plus .primitive (.number a "Counter") (.number b "Counter")

example : int32Add 2147483646 1 = 2147483647 := by
  have preserved := primitive_int32_add_preserved (p := program) (env := []) (type := "Counter")
    (left := .number 2147483646 "Counter") (right := .number 1 "Counter") (result := 2147483647)
    rfl (by decide) (by decide) (by decide) .number .number
  exact (preserved.2.2.mp
    (show IR.EvalIR program [] (add 2147483646 1) (.number 2147483647) from
      .primitive .number .number rfl)).symm

example : int32Add (-2147483647) (-1) = -2147483648 :=
  int32_add_exact (by decide)

example : int32Add 2147483647 (-2147483647) = 0 :=
  int32_add_exact (by decide)

example : ¬ InSignedInt (-2147483648 + -1) := by decide
