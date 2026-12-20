import Buttermilk.LeaseMatchEmission

open Buttermilk.LeaseMatchEmission

private def modules (target : String) : Option (List (String × String)) :=
  match target with
  | "typescript" => some [("lease_match.ts", renderTypeScript)]
  | "go" => some [("lease_match.go", renderGo)]
  | "java" => some renderJava
  | _ => none

def main (args : List String) : IO UInt32 := do
  let [target, directory] := args | do
    IO.eprintln "usage: buttermilk-lease-match-check <typescript|go|java> <generated directory>"
    return 2
  let some files := modules target | do
    IO.eprintln s!"unknown lease match target: {target}"
    return 2
  for (name, expected) in files do
    let path := (System.FilePath.mk directory) / name
    if (← IO.FS.readFile path) != expected then
      IO.eprintln s!"{path}: emitted lease match differs from the Lean reference module"
      return 1
  return 0
