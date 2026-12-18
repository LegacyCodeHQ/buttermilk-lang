import ButtermilkText
import Buttermilk

/-!
# The reference runner, for tests only

`buttermilk-reference <file>` lowers a valid file to its IR and runs each of its
tests with the Lean evaluator, recording the test's name, its call with the
values it gives, each call the entry point makes to a platform, and what it
returns (notebook: reference/tests). It cannot know what a platform does, so it
records each call, `Console.print((x = 0, y = 0))`. Nothing runs on its own, `main`
included: an entry point runs only through its tests (notebook:
reference/effects#main). Each target is compared against it. It is not one of
`buttermilk`'s commands: users run a program through its target.
-/

open Buttermilk ButtermilkText

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let text ← IO.FS.readFile path
    let sources ← loadSources ((System.FilePath.mk path).parent.getD ".") text
    match readProgram text sources with
    | .error errors => IO.eprintln (renderAll errors); pure 2
    | .ok p =>
      if !p.errors.isEmpty then
        IO.eprintln (renderAll p.errors); pure 2
      else
        let program := IR.lowerSource ((System.FilePath.mk path).fileName.getD path) p.forIR
        let mut ok := true
        for (name, record) in IR.runTestsIR program do
          match record with
          | some recorded => for line in recorded do IO.println line
          | none => IO.eprintln s!"error: the test `{name}` does not run"; ok := false
        pure (if ok then 0 else 1)
  | _ => IO.eprintln "usage: buttermilk-reference <file>"; pure 2
