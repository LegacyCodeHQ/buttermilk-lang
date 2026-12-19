/-! Signed integer division truncates toward zero. A zero divisor has no quotient. -/

namespace Buttermilk

def integerQuotient (numerator divisor : Int) : Option Int :=
  if divisor = 0 then none else some (numerator.tdiv divisor)

@[simp] theorem integerQuotient_zero (numerator : Int) :
    integerQuotient numerator 0 = none := by simp [integerQuotient]

end Buttermilk
