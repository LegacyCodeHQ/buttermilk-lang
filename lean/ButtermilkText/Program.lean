import Buttermilk.Check
import Buttermilk.TestRun
import Buttermilk.Names
import Buttermilk.Resolve
import ButtermilkText.Parse

/-!
# Programs of several files

A program is the file checked and every file it imports, directly or not
(notebook: reference/imports). Names are unique across a program until Buttermilk
has namespaces, so its files are combined into one, which `check` checks as it
checks any file: what another file declares comes first, with no position of its
own (line 0), and that file's tests are left out. Around that, the rules of
imports:

| ID | Rule |
| -- | ---- |
| I1 | An import names a file that exists: `shapes` is `shapes.bm` next to the file, `std.lists` the standard library's `lists.bm` |
| I2 | An import takes names the file declares and another file may take: a type, a value, a function that is no entry point, or a platform |
| I3 | A name is declared once in a program, and taken once in a file |
| I4 | A file uses only what it declares or imports; a type brings its parts, choices, operations and functions, and a platform its types and operations |
| I5 | Every imported file is valid, apart from what nothing uses |
| I6 | Imports form no cycle |
| U14 | A file uses every name it imports |
-/

namespace ButtermilkText

open Buttermilk

/-- A program: the file checked, and each file it imports, by the name it is
imported by, `shapes` or `std.lists`, each after the files it imports. -/
structure Program where
  main : File
  deps : List (String × File)

/-- The names a declaration declares at the top level of a program: a type's, a
value's, a function's (`Money.doubled` for a type's), a platform's and its types'. -/
def Decl.declaredNames : Decl → List String
  | .type t => [t.name.text]
  | .value v => [v.name.text]
  | .fn f => [f.name.text]
  | .platform p => p.name.text :: p.types.map (·.2.name.text)
  | _ => []

/-- The name another file may import a declaration by: a type's, a value's, a
platform's, or a function's that is no entry point and belongs to no type. -/
def Decl.exportName? : Decl → Option String
  | .type t => some t.name.text
  | .value v => some v.name.text
  | .fn f => if f.entry || f.method then none else some f.name.text
  | .platform p => some p.name.text
  | _ => none

/-- The top-level name a use needs: a type's function's, part's, choice's or
operation's type, a platform's operation's platform; none for a name in scope. -/
def Use.owner : Use → Option String
  | .type n | .value n | .contract n => some n
  | .fn n => some ((n.splitOn ".").headD n)
  | .contractOp c _ => some c
  | .part t _ _ | .choice t _ | .op t _ => some t
  | .inScope _ => none

/-- The files a file's imports reach, directly or not, each once, the program's
order kept. -/
def Program.reach (p : Program) (f : File) : List (String × File) :=
  let step := fun (keys : List String) =>
    (keys ++ (p.deps.filter (keys.contains ·.1)).flatMap (·.2.imports.map Import.module)).eraseDups
  let start := f.imports.map Import.module
  let keys := (List.range (p.deps.length + 1)).foldl (fun ks _ => step ks) start
  p.deps.filter (keys.contains ·.1)

/-- A file combined with what it imports: the other files' declarations first,
without their tests and, for checking, with no positions of their own (line 0), so
that their errors are told from the file's; then its own; each call of a type's
function resolved. -/
def Program.combined (p : Program) (f : File) (keepPositions : Bool := false) : File :=
  let other := (p.reach f).flatMap fun (_, g) =>
    (g.decls.filter fun | .test _ => false | _ => true).map fun d =>
      if keepPositions then d else Decl.mapPositions (fun _ => ⟨0, 0⟩) d
  File.resolve { f with decls := other ++ f.decls }

/-- The program as one file for its IR: as `combined`, each declaration keeping
where it is in its own file. -/
def Program.forIR (p : Program) : File := p.combined p.main (keepPositions := true)

/-- An error, at a name. -/
def errorAtName (id : ErrorId) (message fix : String) (name : Name) : Error :=
  { id, message, position := name.position, found := .text name.text, fix }

/-- The import that brings a file into the program: the first of `f`'s whose reach
holds it. -/
def Program.importOf? (p : Program) (f : File) (key : String) : Option Import :=
  f.imports.find? fun i =>
    i.module == key || (p.deps.lookup i.module |>.map (p.reach ·) |>.getD []).any (·.1 == key)

/-- The errors in a file's imports, in the program: names another file does not
declare or may not give (I2), clashes (I3), names it uses but does not import (I4),
and names it imports but does not use (U14). -/
def Program.importErrors (p : Program) (f : File) : List Error :=
  let combined := p.combined f
  let own := f.decls.flatMap Decl.declaredNames
  let reached := p.reach f
  -- I2: each name taken is one the file gives.
  let taken := f.imports.flatMap fun i =>
    match p.deps.lookup i.module with
    | none => []
    | some g => i.names.map fun n => (i, n, g)
  let i2 := taken.filterMap fun (i, n, g) =>
    if (g.decls.filterMap Decl.exportName?).contains n.text then none
    else some (errorAtName .I2
      (if (g.decls.flatMap Decl.declaredNames).contains n.text then
        s!"`{n.text}` in `{i.module}` is an entry point or a type's function, so no other file takes it"
       else s!"`{i.module}` declares no `{n.text}`")
      s!"take a type, a value, a function or a platform `{i.module}` declares" n)
  -- I3: a name taken twice, or taken and declared here.
  let names := taken.map (·.2.1)
  let i3 := (names.zipIdx.filterMap fun (n, k) =>
      if (names.take k).any (·.text == n.text) then
        some (errorAtName .I3 s!"`{n.text}` is already imported" "take it once" n)
      else if own.contains n.text then
        some (errorAtName .I3 s!"`{n.text}` is declared in this file too" "take it, or declare it: not both" n)
      else none) ++
    -- names declared in two files of the program
    (reached.zipIdx.flatMap fun ((key, g), k) =>
      let earlier := (reached.take k).flatMap (·.2.decls.flatMap Decl.declaredNames) ++ own
      ((g.decls.flatMap Decl.declaredNames).filter fun n =>
          earlier.contains n && !(names.any (·.text == n))).eraseDups.filterMap fun n =>
        (p.importOf? f key).map fun i =>
          errorAtName .I3
            (if own.contains n then s!"`{n}` is declared in `{key}` and in this file"
             else s!"`{n}` is declared in `{key}` and in another file of the program")
            "names are unique across a program: rename one" (i.path.headD ⟨key, f.endsAt⟩))
  -- I4 and U14: what the file uses, against what it declares and imports.
  let uses := (f.decls.flatMap (Decl.uses combined)) ++
    (f.decls.flatMap fun | .test t => t.bodyUses combined | _ => [])
  let owners := (uses.filterMap Use.owner).eraseDups
  let platformOf := fun (n : String) =>
    (reached.flatMap (·.2.decls)).findSome? fun
      | .platform pd => if pd.types.any (·.2.name.text == n) then some pd.name.text else none
      | _ => none
  let imported := names.map (·.text)
  let visible := fun (n : String) =>
    own.contains n || builtinNames.contains n || imported.contains n ||
      (platformOf n).any imported.contains
  let elsewhere := reached.flatMap (·.2.decls.flatMap Decl.declaredNames)
  let occurrences := (File.occurrences combined).filter (·.name.position.line != 0)
  let i4 := owners.filterMap fun n =>
    if elsewhere.contains n && !visible n then
      let at_ := (occurrences.find? (·.name.text == n)).map (·.name) |>.getD ⟨n, f.endsAt⟩
      some (errorAtName .I4 s!"`{n}` is declared in another file, and this file does not import it"
        s!"import it: `import … \{ {n} }`" at_)
    else none
  let used := owners ++ owners.filterMap platformOf
  let refused := i2.map (·.position)
  let u14 := (taken.map (·.2.1)).filterMap fun n =>
    if used.contains n.text || refused.contains n.position then none
    else some (errorAtName .U14 s!"`{n.text}` is imported, but never used" "remove it from the import" n)
  i2 ++ i3 ++ i4 ++ u14

/-- The errors in a file as part of a program: its imports', then its own, those of
other files left out. -/
def Program.fileErrors (p : Program) (f : File) (runTests : Bool) : List Error :=
  match p.importErrors f with
  | [] =>
    let combined := p.combined f
    let errors := (if runTests then checkAll combined else check combined).filter
      (·.position.line != 0)
    -- A program has an entry point of its own file (U13), not of another's.
    let entryless := !(f.decls.any fun | .fn g => g.entry | _ => false)
    let errors := errors.filter (·.id != .U13)
    errors ++ (if entryless && runTests then [{
      id := .U13
      message := "the program has no entry point, so nothing in it is used"
      position := f.endsAt
      found := .endOfFile
      fix := "mark a function the platform calls `entry`: `entry fn main(): ExitCode`" }] else [])
  | errors => errors

/-- Whether an error is for something nothing uses. -/
def isUnusedError (e : Error) : Bool := e.id.code.startsWith "U"

/-- The errors in a program: each imported file with errors (I5), at the import that
brings it; otherwise the checked file's, its tests run. -/
def Program.errors (p : Program) : List Error :=
  let broken := p.deps.filterMap fun (key, g) =>
    let errors := (p.fileErrors g false).filter (!isUnusedError ·)
    if errors.isEmpty then none
    else (p.importOf? p.main key).map fun i =>
      errorAtName .I5 s!"`{key}` has errors: check it on its own"
        s!"buttermilk check {key.replace "." "/"}.bm" (i.path.headD ⟨key, p.main.endsAt⟩)
  if broken.isEmpty then p.fileErrors p.main true else broken.eraseDups

/-- The file a name is declared in, by the name it is imported by; `main` for the
checked file's, and `""` for a built-in. -/
def Program.fileOf (p : Program) (main : String) (name : String) : String :=
  if builtinNames.contains name then ""
  else ((p.deps.find? fun (_, g) => (g.decls.flatMap Decl.declaredNames).contains name).map (·.1)).getD main

/-- The program's files, each after those it imports, the checked file's last, each
with what it imports: each file's name and the names it takes. -/
def Program.files (p : Program) (main : String) : List (String × List (String × List String)) :=
  let imports := fun (f : File) => f.imports.map fun i => (i.module, i.names.map (·.text))
  p.deps.map (fun (key, g) => (key, imports g)) ++ [(main, imports p.main)]

/-- The name of the file an import names, from the folder of the importing file:
`shapes.bm`, `std/lists.bm` for the standard library's. -/
def _root_.Buttermilk.Import.fileName (i : Import) : String := "/".intercalate (i.path.map (·.text)) ++ ".bm"

/-- Read a program from its files' texts: the checked file's, and every other's by
the name it is imported by. A file named but not given does not exist (I1), and
imports that come back to a file are a cycle (I6). Reading errors stop it. -/
def readProgram (text : String) (sources : List (String × String)) : Except (List Error) Program := do
  let main ← (parse text).mapError fun e => [e]
  let mut deps : List (String × File) := []
  let mut errors : List Error := []
  -- Depth-first, so each file comes after those it imports.
  let rec visit (fuel : Nat) (stack : List String) (key : String) (i : Import)
      (deps : List (String × File)) : Except (List Error) (List (String × File)) :=
    match fuel with
    | 0 => .ok deps
    | fuel + 1 =>
      if stack.contains key then
        .error [errorAtName .I6 s!"`{key}` imports, directly or not, a file that imports it"
          "imports form no cycle: move what both use to a file of its own" (i.path.headD ⟨key, ⟨1, 1⟩⟩)]
      else if deps.any (·.1 == key) then .ok deps
      else
        match sources.lookup key with
        | none => .error [errorAtName .I1 s!"there is no file `{i.fileName}` to import"
            s!"write `{i.fileName}`, or import a file that exists" (i.path.headD ⟨key, ⟨1, 1⟩⟩)]
        | some text =>
          match parse text with
          | .error _ => .error [errorAtName .I5 s!"`{key}` cannot be read: check it on its own"
              s!"buttermilk check {i.fileName}" (i.path.headD ⟨key, ⟨1, 1⟩⟩)]
          | .ok g => do
            let deps ← g.imports.foldlM (fun ds j => visit fuel (key :: stack) j.module j ds) deps
            .ok (deps ++ [(key, g)])
  for i in main.imports do
    match visit (sources.length + 1) [] i.module i deps with
    | .ok ds => deps := ds
    | .error es =>
      -- An error in another file is reported at this file's import that reaches it.
      errors := errors ++ es.map fun e => { e with position := (i.path.headD ⟨i.module, e.position⟩).position }
  if errors.isEmpty then .ok { main, deps } else .error errors

/-- The files a text imports, by the name each is imported by; none for text that
cannot be read. -/
def importsOf (text : String) : List Import :=
  match parse text with
  | .ok file => file.imports
  | .error _ => []

end ButtermilkText
