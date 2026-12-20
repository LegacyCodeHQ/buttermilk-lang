import Buttermilk.IntSubtraction
open Buttermilk

#guard int32Sub (-2147483648) 1 == 2147483647
#guard int32Sub 2147483647 (-1) == -2147483648
example : WrappingSub 2147483647 (-1) (-2147483648) := by
  rw [wrappingSub_iff]
  decide
example : NumberSub (-1) (-2147483648) 2147483647 := by
  rw [numberSub_iff (by decide) (by decide) (by decide)]
  decide
