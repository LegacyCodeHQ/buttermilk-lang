import ButtermilkText
import Buttermilk
import ButtermilkTest.Format

/-! What platforms' operations promise and assume (notebook: reference/promises). -/

namespace ButtermilkTest.Promises

open Buttermilk ButtermilkText
open ButtermilkTest.Format (formatsAs)

def firstLine (name text : String) : String :=
  let out := checkCommand name text
  if out.exit == 0 then "ok" else (out.stderr.splitOn "\n").headD ""

def notes (syncFailed : String := "    promises current(path) == showing(outcome = outcome)\n    assumes \"the system replaces a notification with the same identifier\"\n")
    (clear : String := "    promises current(path) == nothing\n") : String :=
  "type Path: string\ntype Outcome: ok | failed\ntype Shown: nothing | showing(outcome: Outcome)\n\n" ++
  "platform Notifications {\n  fn current(path: Path): Shown\n  fn syncFailed(path: Path, outcome: Outcome): unit\n" ++
  syncFailed ++ "  fn clear(path: Path): unit\n" ++ clear ++ "}\n\n" ++
  "entry fn run(path: Path, outcome: Outcome): Shown needs { Notifications } {\n" ++
  "  Notifications.syncFailed(path, outcome)\n  Notifications.clear(path)\n" ++
  "  let shown: Shown = Notifications.current(path)\n  return match shown {\n" ++
  "    nothing => shown\n    showing => showing(outcome = shown.outcome)\n  }\n}\n"

-- Promises and assumptions are read, checked and formatted.
#guard firstLine "notes.bm" (notes) == "ok"
-- Formatted, the platform's members are in groups (notebook: reference/formatting, F7).
def notesLaidOut : String :=
  (notes).replace
    ("  fn current(path: Path): Shown\n  fn syncFailed(path: Path, outcome: Outcome): unit\n" ++
      "    promises current(path) == showing(outcome = outcome)\n" ++
      "    assumes \"the system replaces a notification with the same identifier\"\n" ++
      "  fn clear(path: Path): unit\n    promises current(path) == nothing\n")
    ("  fn current(path: Path): Shown\n\n  fn clear(path: Path): unit\n    promises current(path) == nothing\n\n" ++
      "  fn syncFailed(path: Path, outcome: Outcome): unit\n" ++
      "    promises current(path) == showing(outcome = outcome)\n" ++
      "    assumes \"the system replaces a notification with the same identifier\"\n")
#guard notesLaidOut != notes
#guard formatsAs (notes) notesLaidOut
#guard formatsAs notesLaidOut notesLaidOut
#guard formatsAs ((notes).replace "\n    promises current(path) == nothing\n" " promises current(path) == nothing\n")
  notesLaidOut

-- A promise reads only the operation's parameters, its platform's queries, and the
-- choices of what it is compared with (C7).
#guard firstLine "notes.bm" (notes (clear := "    promises current(other) == nothing\n")) ==
  "error[C7]: this promise of `Notifications.clear` reads `other`, which is no parameter of it, no query of `Notifications`, and no choice of what it is compared with"
#guard firstLine "notes.bm" (notes (clear := "    promises clear(path) == nothing\n")) ==
  "error[C7]: this promise of `Notifications.clear` reads `clear`, which is no parameter of it, no query of `Notifications`, and no choice of what it is compared with"
#guard firstLine "notes.bm" (notes (syncFailed := "    promises current(path) == outcome\n")) ==
  "error[C7]: this promise of `Notifications.syncFailed` compares values of two types"
#guard firstLine "notes.bm" (notes (syncFailed := "    promises current(path) == showing(outcome = path)\n")) ==
  "error[C7]: this promise of `Notifications.syncFailed` compares values of two types"
-- It reads a query, or nothing could check it (C8).
#guard firstLine "notes.bm" (notes (syncFailed := "    promises outcome == ok\n")) ==
  "error[C8]: this promise of `Notifications.syncFailed` reads none of `Notifications`'s queries, so nothing could ever check it"
-- An assumption says something (C9).
#guard firstLine "notes.bm" (notes (syncFailed := "    assumes \"  \"\n")) ==
  "error[C9]: this assumption of `Notifications.syncFailed` says nothing"
-- Promises come before assumptions, which are in quotes (P37).
#guard firstLine "notes.bm" (notes (syncFailed := "    assumes \"it replaces\"\n    promises current(path) == showing(outcome = outcome)\n")) ==
  "error[P37]: write every `promises` before the `assumes` clauses"
#guard firstLine "notes.bm" (notes (syncFailed := "    assumes it replaces\n")) ==
  "error[P37]: expected what the operation assumes, in quotes, after `assumes`"
-- Only a platform's operation promises or assumes (P38).
#guard firstLine "f.bm" "type N: int\nfn f(n: N): N\n  promises n == 1\n{\n  return n\n}\n" ==
  "error[P38]: `promises` belongs to a platform's operation; a function states what it guarantees with `ensures`"

-- They travel through the IR, for the agent.
#guard ((irCommand "notes.bm" (notes)).stdout.splitOn "[\"the system replaces a notification with the same identifier\"]").length == 2
#guard ((irCommand "notes.bm" (notes)).stdout.splitOn "\"query\": \"current\"").length == 3

-- `buttermilk review` lists each assumption, where it is declared.
#guard (reviewCommand "notes.bm" (notes)).stdout ==
  "Notifications.syncFailed (notes.bm:9): the system replaces a notification with the same identifier"
#guard (reviewCommand "notes.bm" (notes (syncFailed := ""))).stdout == ""

-- A query only a promise reads is used: the promise's tests call it, and compare
-- what it answers whole.
def summaries : String :=
  "type Summary: string\ntype Shown: none | showing(summary: Summary)\n\n" ++
  "platform Notifications {\n  fn current(): Shown\n  fn summarize(summary: Summary): unit\n" ++
  "    promises current() == showing(summary = summary)\n}\n\n" ++
  "entry fn run(summary: Summary): Summary needs { Notifications } {\n" ++
  "  Notifications.summarize(summary)\n  return summary\n}\n"

#guard firstLine "summaries.bm" summaries == "ok"

end ButtermilkTest.Promises
