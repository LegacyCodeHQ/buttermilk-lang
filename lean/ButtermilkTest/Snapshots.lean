import ButtermilkText

/-! `buttermilk test`: each test's recording compared with the program's snapshot
file (notebook: reference/tests#snapshots). -/

namespace ButtermilkTest.Snapshots

open Buttermilk ButtermilkText

def program (greeting : String) : String :=
  "platform Console {\n  fn print(line: Line): unit\n}\ntype Line: string\n" ++
  "entry fn greet(name: Line): Line needs { Console } {\n  Console.print(name)\n  return \"" ++ greeting ++ "\"\n}\n" ++
  "test ada {\n  greet(\"Ada\")\n}\n"

def recorded (greeting : String) : String :=
  match updateCommand "greet.bm" (program greeting) [] none with
  | .ok (text, _) => text
  | .error _ => ""

-- The snapshot is what the reference records: the call, each platform call, and
-- what the entry point returns.
#guard recorded "hello" == "test ada\n  greet(\"Ada\")\n  Console.print(\"Ada\")\n  returns \"hello\"\n"
#guard snapshotName "greet.bm" == "greet.snapshot"

-- Matching recordings print nothing.
#guard testCommand "greet.bm" (program "hello") [] (some (recorded "hello")) == { stdout := "", stderr := "", exit := 0 }

-- A changed result fails, and shows what changed.
#guard (testCommand "greet.bm" (program "bye") [] (some (recorded "hello"))).stderr ==
  "test `ada` differs from its snapshot:\n  - returns \"hello\"\n  + returns \"bye\"\n\n" ++
  "if the change is meant: review the recordings, then run `buttermilk test --update greet.bm` to keep them in `greet.snapshot`"
#guard (testCommand "greet.bm" (program "bye") [] (some (recorded "hello"))).exit == 1

-- A call that returns nothing is recorded too, so a different one fails.
#guard (testCommand "greet.bm" ((program "hello").replace "greet(\"Ada\")" "greet(\"Grace\")") []
    (some (recorded "hello"))).stderr.startsWith
  "test `ada` differs from its snapshot:\n  - greet(\"Ada\")\n  + greet(\"Grace\")\n  - Console.print(\"Ada\")\n  + Console.print(\"Grace\")"

-- Without a snapshot file, nothing passes until one is kept.
#guard (testCommand "greet.bm" (program "hello") [] none).stderr ==
  "error: `greet.snapshot` does not exist: review the recordings, then run `buttermilk test --update greet.bm` to keep them in `greet.snapshot`"

-- A test the snapshot lacks, and one the file no longer has.
#guard (testCommand "greet.bm" ((program "hello").replace "test ada" "test grace") [] (some (recorded "hello"))).stderr.startsWith
  "test `grace` has no snapshot\n\nthe snapshot has test `ada`, which the file no longer has"

-- An update says which tests it recorded, changed or dropped.
#guard (match updateCommand "greet.bm" (program "bye") [] (some (recorded "hello")) with
  | .ok (_, said) => said.stdout | .error _ => "") == "greet.snapshot: changed `ada`"
#guard (match updateCommand "greet.bm" (program "hello") [] none with
  | .ok (_, said) => said.stdout | .error _ => "") == "greet.snapshot: recorded `ada`"
#guard (match updateCommand "greet.bm" (program "hello") [] (some (recorded "hello")) with
  | .ok (_, said) => said.stdout | .error _ => "x") == ""

-- In a long line, only the part that changed is shown, with some context.
#guard changedSpan ("(a = 1, " ++ String.ofList (List.replicate 60 'x') ++ ", z = 2)")
    ("(a = 1, " ++ String.ofList (List.replicate 60 'x') ++ ", z = 3)") ==
  ("…" ++ String.ofList (List.replicate 34 'x') ++ ", z = 2)", "…" ++ String.ofList (List.replicate 34 'x') ++ ", z = 3)")

end ButtermilkTest.Snapshots
