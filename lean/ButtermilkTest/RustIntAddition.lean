import Buttermilk.RustIntAddition

open Buttermilk
open Buttermilk.RustIntAddition

private def program : IR.Program :=
  { source := "counter.bm"
    types := [{ name := "Counter", builtin := false, at_ := none, body := .stored "int" }]
    operations := [], contracts := [], values := [], functions := [] }

private def add (a b : Int) : IR.Expr :=
  .call "Counter" .plus .primitive (.number a "Counter") (.number b "Counter")

example : WrappingAdds 2147483646 1 2147483647 :=
  (primitive_rust_add_preserved (p := program) (env := []) (type := "Counter")
    (left := .number 2147483646 "Counter") (right := .number 1 "Counter") (result := 2147483647)
    rfl (by decide) (by decide) (by decide) .number .number).mp
    (show IR.EvalIR program [] (add 2147483646 1) (.number 2147483647) from
      .primitive .number .number rfl)

example : WrappingAdds (-2147483647) (-1) (-2147483648) :=
  (wrapping_adds_exact (by decide)).mpr rfl

example : WrappingAdds 2147483647 (-2147483647) 0 :=
  (wrapping_adds_exact (by decide)).mpr rfl

example : WrappingAdds 2147483647 1 (-2147483648) := by
  unfold WrappingAdds InSignedInt intMin intMax
  decide

example : ¬ WrappingAdds 2147483647 1 2147483648 := by
  unfold WrappingAdds InSignedInt intMin intMax
  decide

example : WrappingAdds (-2147483648) (-1) 2147483647 :=
  (rust_wrapping_add_iff).mpr (by decide)
