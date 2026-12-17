import ButtermilkText
import Buttermilk

/-!
# The reference runner, for tests only

`buttermilk-reference <file>` lowers a valid file to its IR and runs the IR's
`main` with the Lean evaluator. It cannot know what an implementation of a contract
does, so it records each call `main` makes, `Console.print((x = 0, y = 0))`; then
runs each test, recording its name, the call with its values, each call to a
contract and what it returns (notebook: reference/tests); then `exit N`, and exits
with `main`'s exit code (notebook: reference/contracts). Each
target is compared against it. It is not one of `buttermilk`'s commands: users run
a program through its target.
-/

open Buttermilk ButtermilkText

def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let text ← IO.FS.readFile path
    match parse text with
    | .error e => IO.eprintln e.render; pure 2
    | .ok file =>
      if !(checkAll file).isEmpty then
        IO.eprintln (renderAll (checkAll file)); pure 2
      else
        let program := IR.lower ((System.FilePath.mk path).fileName.getD path) file
        match IR.runIR program with
        | some (lines, code) =>
          for line in lines do IO.println line
          for (name, record) in IR.runTestsIR program do
            match record with
            | some recorded => for line in recorded do IO.println line
            | none => IO.eprintln s!"error: the test `{name}` does not run"
          -- The OS keeps the lowest 8 bits, as Node and Go do.
          IO.println s!"exit {code % 256}"
          pure (code % 256).toNat.toUInt32
        | none => IO.eprintln "error: no `main` to run, or it does not run"; pure 2
  | _ => IO.eprintln "usage: buttermilk-reference <file>"; pure 2
