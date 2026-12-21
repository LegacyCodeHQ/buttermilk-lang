import Buttermilk.TargetDivision

open Buttermilk

example : wordDivide false (-5) 2 = some (-2) := by decide

example : wordDivide false (-2147483648) (-1) = some (-2147483648) := by decide

example : wordDivide true (-9223372036854775808) (-1) = some (-9223372036854775808) := by decide

example : bigintDivide (-9223372036854775808) (-1) = some (-9223372036854775808) := by decide

example : wordDivide false 1 0 = none ∧ wordDivide true 1 0 = none ∧ bigintDivide 1 0 = none := by decide
