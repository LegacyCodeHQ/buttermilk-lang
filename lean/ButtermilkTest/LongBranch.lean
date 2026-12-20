import Buttermilk.LongBranch

open Buttermilk

example : Int64.ofInt 9007199254740992 < Int64.ofInt 9007199254740993 :=
  decide_eq_true_eq.mp ((int64_less_agrees (by decide) (by decide)).trans (by decide))

example : ¬Int64.ofInt 9007199254740993 < Int64.ofInt 9007199254740993 :=
  decide_eq_false_iff_not.mp ((int64_less_agrees (by decide) (by decide)).trans (by decide))

example : Int64.ofInt (-9223372036854775808) < Int64.ofInt 9223372036854775807 :=
  decide_eq_true_eq.mp ((int64_less_agrees (by decide) (by decide)).trans (by decide))

private def program : IR.Program :=
  { source := "revision.bm"
    types := [{ name := "Revision", builtin := false, at_ := none, body := .stored "long" }]
    operations := [], contracts := [], values := [], functions := [] }

example :
    IR.EvalBodyIR program []
      [.select "decision" "string" ⟨1, 1⟩
        (.comparison .less (.number 9007199254740992 "Revision") (.number 9007199254740993 "Revision"))
        [("holds", ([], .text "reject" "string")), ("fails", ([], .text "accept" "string"))]]
      (.ref .local "decision" "string") (.text "reject") :=
  (long_less_branch_preserved .number .number
    (int64_less_agrees (by decide) (by decide))).mpr
    ⟨.text "reject", .ret .text, .ret (.scoped (by decide) rfl)⟩

example :
    IR.EvalBodyIR program []
      [.select "decision" "string" ⟨1, 1⟩
        (.comparison .less (.number 9007199254740993 "Revision") (.number 9007199254740993 "Revision"))
        [("holds", ([], .text "reject" "string")), ("fails", ([], .text "accept" "string"))]]
      (.ref .local "decision" "string") (.text "accept") :=
  (long_less_branch_preserved .number .number rfl).mpr
    ⟨.text "accept", .ret .text, .ret (.scoped (by decide) rfl)⟩
