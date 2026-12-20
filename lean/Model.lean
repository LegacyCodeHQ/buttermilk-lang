import ButtermilkText
import Buttermilk.ModelCheck

open Buttermilk ButtermilkText

private def checkModel (args : List String) : IO UInt32 := do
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

private def saved (config : System.FilePath) : IO UInt32 := do
  let text ← IO.FS.readFile config
  let lines := ((text.splitOn "\n").map (·.trimAscii.toString)).filter fun line =>
    !line.isEmpty && !line.startsWith "#"
  let file :: initial :: depth :: rules := lines
    | IO.eprintln s!"{config}: expected file, initial value, depth and checks"
      return 2
  unless rules.any (fun r => r == "deadlock" ||
      ["keep=", "always=", "reach=", "sticky=", "only=", "goal=", "pair=", "probe="].any
        (r.startsWith ·)) do
    IO.eprintln s!"{config}: expected at least one assertion"
    return 2
  let path := config.parent.getD "." / file
  checkModel (path.toString :: initial :: depth :: rules)

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--config", path] => saved path
    | "--config" :: _ => IO.eprintln "usage: buttermilk-model --config FILE"; return 2
    | _ => checkModel args
  catch e =>
    IO.eprintln (toString e)
    return 2
