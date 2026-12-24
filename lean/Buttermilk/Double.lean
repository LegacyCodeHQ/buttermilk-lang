namespace Buttermilk

/-- Parse the significand as a natural so there is only one binary64 rounding.
Apply the sign last to retain negative zero. -/
def decimalBits? (text : String) : Option UInt64 := do
  let negative := text.startsWith "-"
  let unsigned := if negative then (text.drop 1).toString else text
  let [whole, fraction] := unsigned.splitOn "." | none
  guard (!whole.isEmpty && !fraction.isEmpty)
  let digits ← (whole ++ fraction).toNat?
  let value := Float.ofScientific digits true fraction.length
  guard value.isFinite
  return (if negative then -value else value).toBits

def decimalBits (text : String) : UInt64 := (decimalBits? text).getD 0

end Buttermilk
