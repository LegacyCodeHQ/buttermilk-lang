import ButtermilkText

private def boundedCalls (extra spec : String) : Bool :=
  let source := "type Name: string
type Names: list<Name>
op Names: append
type Mode: writing | erasing
platform Log {
  fn mode(): Mode
  fn write(name: Name): unit
  fn erase(name: Name): unit
}
entry fn report(names: Names): Names needs { Log } {
  return for name in names with kept = [] {
    let mode: Mode = Log.mode()
    " ++ extra ++ "
    let chosen: Name = match mode {
      writing => {
        Log.write(name)
        name
      }
      erasing => {
        Log.erase(name)
        name
      }
    }
    kept.append(chosen)
  }
}
"
  match ButtermilkText.readProgram source [] with
  | .error _ => false
  | .ok p => p.errors.isEmpty && (ButtermilkText.Equations.verify p.forIR spec).isOk

private def oneCall := r#"[["callBound","report",["kept"],"Log",["write","erase"],1]]"#
#guard boundedCalls "" oneCall
#guard !boundedCalls "Log.erase(name)" oneCall
#guard !boundedCalls "" (oneCall.replace "[\"kept\"]" "[]")
#guard !boundedCalls "" (oneCall.replace "kept" "missing")
#guard !boundedCalls "" (oneCall.replace "erase" "typo")
#guard !boundedCalls "" (oneCall.replace "write" "mode")
#guard boundedCalls "" (oneCall.replace "1]]" "2]]")
