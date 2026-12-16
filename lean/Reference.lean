import ButtermilkText
import Buttermilk

/-!
# The reference runner, for tests only

`buttermilk-reference <file>` lowers a valid file to its IR and runs the IR's
`main` with the Lean evaluator, as targets run it: it prints each line
`Console.print` prints and exits with `main`'s exit code. The
TypeScript target is compared against it (`make typescript`). It is not one of
`buttermilk`'s commands: users run a program through its target.
-/

open Buttermilk ButtermilkText

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let text ← IO.FS.readFile path
    match parse text with
    | .error e => IO.eprintln e.render; pure 2
    | .ok file =>
      if !(check file).isEmpty then
        IO.eprintln (renderAll (check file)); pure 2
      else
        match IR.runIR (IR.lower ((System.FilePath.mk path).fileName.getD path) file) with
        | some (lines, code) =>
          for line in lines do IO.println line
          -- The OS keeps the lowest 8 bits, as Node and Go do.
          pure (code % 256).toNat.toUInt32
        | none => IO.eprintln "error: no `main` to run, or it does not run"; pure 2
  | _ => IO.eprintln "usage: buttermilk-reference <file>"; pure 2
