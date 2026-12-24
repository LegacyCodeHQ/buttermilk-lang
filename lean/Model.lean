import ButtermilkText.SnapshotIO
import ButtermilkText
import ButtermilkText.Equations
import Buttermilk.ModelCheck

open Buttermilk ButtermilkText

private def checkedProgram (path : String) (run : ButtermilkText.Program → IO UInt32) : IO UInt32 := do
  let text ← IO.FS.readFile path
  let sources ← loadSources ((System.FilePath.mk path).parent.getD ".") text
  match readProgram text sources with
  | .error errors => IO.eprintln (renderAll errors); return 2
  | .ok p =>
    let errors := p.errors
    if !errors.isEmpty then
      IO.eprintln (renderAll errors)
      return 2
    run p

private def checkModel (args : List String) (prepared : Option File := none) : IO UInt32 := do
  let path :: initial :: limit :: checks := args
    | IO.eprintln "usage: buttermilk-model FILE INITIAL DEPTH [checks...]"
      return 2
  let some depth := limit.toNat? | IO.eprintln "expected a natural depth"; return 2
  let run : File → IO UInt32 := fun file => do
    match ModelCheck.run file initial depth checks with
    | .error e => IO.eprintln e; return 2
    | .ok (code, summary) => IO.println summary; return code.toUInt32
  match prepared with
  | some file => run file
  | none => checkedProgram path fun p => run p.forIR

private def saved (config : System.FilePath)
    (prepared : Option (String × File) := none) : IO UInt32 := do
  let text ← IO.FS.readFile config
  let lines := ((text.splitOn "\n").map (·.trimAscii.toString)).filter fun line =>
    !line.isEmpty && !line.startsWith "#"
  let file :: initial :: depth :: rules := lines
    | IO.eprintln s!"{config}: expected file, initial value, depth and checks"
      return 2
  unless rules.any (fun r => r == "deadlock" ||
      ["keep=", "always=", "reach=", "sticky=", "only=", "goal=", "pair=", "commute=", "probe="].any
        (r.startsWith ·)) do
    IO.eprintln s!"{config}: expected at least one assertion"
    return 2
  let path := config.parent.getD "." / file
  let args := path.toString :: initial :: depth :: rules
  match prepared with
  | none => checkModel args
  | some (source, checked) =>
    unless (← IO.FS.realPath path) == (← IO.FS.realPath source) do
      IO.eprintln s!"{config} must refer to {source}"
      return 2
    checkModel args (some checked)

private def batch (source config : String) (out : System.FilePath) (rules : List String) : IO UInt32 := do
  let name := (System.FilePath.mk source).fileName.getD source
  if let some error := fileNameOutcome? name then
    IO.eprintln error.stderr
    return error.exit
  checkedProgram source fun program => do
    let file := program.forIR
    let ir := IR.lowerSource name file
    let mut records := []
    for (test, lines) in IR.runTestsIR ir do
      let some lines := lines | IO.eprintln s!"test {test} did not run"; return 1
      records := (test, lines) :: records
    let recorded := records.reverse
    let snapshots := compareRecordings name recorded (← readSnapshots (snapshotPath source))
    if snapshots.exit != 0 then
      IO.eprintln snapshots.stderr
      return snapshots.exit
    for path in rules do
      match Equations.verify file (← IO.FS.readFile path) with
      | .ok message => IO.println message
      | .error e => IO.eprintln s!"{path}: {e}"; return 1
    let code ← saved config (some (source, file))
    if code != 0 then return code
    let stem := stemOf name
    IO.FS.createDirAll out
    IO.FS.writeFile (out / "program.json")
      ((programJson (withAppendHelpers file ir) (program.fileOf stem) (program.files stem)).pretty ++ "\n")
    IO.FS.writeFile (out / "reference.txt") (String.join (recorded.map fun r => snapshotText r.2))
    return 0

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | "--batch" :: source :: config :: out :: first :: more => batch source config out (first :: more)
    | "--batch" :: _ => IO.eprintln "usage: buttermilk-model --batch FILE CONFIG OUT RULES..."; return 2
    | ["--equations", path, spec] => checkedProgram path fun program => do
      let file := program.forIR
      match Equations.verify file (← IO.FS.readFile spec) with
      | .ok message => IO.println message; return 0
      | .error e => IO.eprintln e; return 1
    | "--equations" :: _ => IO.eprintln "usage: buttermilk-model --equations FILE RULES"; return 2
    | ["--config", path] => saved path
    | "--config" :: _ => IO.eprintln "usage: buttermilk-model --config FILE"; return 2
    | _ => checkModel args
  catch e =>
    IO.eprintln (toString e)
    return 2
