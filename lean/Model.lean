import ButtermilkText
import Buttermilk.ModelCheck

open Buttermilk ButtermilkText

def main (args : List String) : IO UInt32 := do
  let path :: initial :: limit :: checks := args
    | IO.eprintln "usage: buttermilk-model FILE INITIAL DEPTH [checks...]"
      return 2
  let some depth := limit.toNat? | IO.eprintln "expected a natural depth"; return 2
  let text ← IO.FS.readFile path
  let sources ← loadSources ((System.FilePath.mk path).parent.getD ".") text
  match readProgram text sources with
  | .error errors => IO.eprintln (renderAll errors); return 2
  | .ok p =>
    let errors := p.errors
    if !errors.isEmpty then
      IO.eprintln (renderAll errors)
      return 2
    match ModelCheck.run p.forIR initial depth checks with
    | .error e => IO.eprintln e; return 2
    | .ok (code, summary) => IO.println summary; return code.toUInt32
