import Buttermilk.TypeScriptLeaseMatch

def main (args : List String) : IO UInt32 := do
  let [path] := args | do
    IO.eprintln "usage: buttermilk-ts-lease-check <generated/lease_match.ts>"
    return 2
  let actual ← IO.FS.readFile path
  if actual == Buttermilk.TypeScriptLeaseMatch.renderModule then
    return 0
  IO.eprintln s!"{path}: emitted lease match differs from the Lean reference module"
  return 1
