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
  | .part t _ _ | .choice t _ | .handles t _ | .op t _ => some t
  | .inScope _ | .input _ | .output _ => none

/-- The files a file's imports reach, directly or not, each once, the program's
order kept. -/
def Program.reach (p : Program) (f : File) : List (String × File) :=
  let step := fun (keys : List String) =>
    (keys ++ (p.deps.filter (keys.contains ·.1)).flatMap (fun d => (d.2.imports.filter Import.takesSource).map Import.module)).eraseDups
  let start := (f.imports.filter Import.takesSource).map Import.module
  let keys := (List.range (p.deps.length + 1)).foldl (fun ks _ => step ks) start
  p.deps.filter (keys.contains ·.1)

/-- A file combined with what it imports: the other files' declarations first,
without their tests and, for checking, with no positions of their own (line 0), so
that their errors are told from the file's; then its own; each call of a type's
function resolved. -/
def Program.combined (p : Program) (f : File) (keepPositions : Bool := false) : File :=
  let other := (p.reach f).flatMap fun (_, g) =>
    (g.decls.filter fun | .test _ => false | _ => true).map fun d =>
      ((if keepPositions then d else Decl.mapPositions (fun _ => ⟨0, 0⟩) d), g.imports)
  let all : List (Decl × List Import) := other ++ f.decls.map (·, f.imports)
  File.resolveDeclarations { f with decls := all.map Prod.fst } all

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

/-- The names a declaration declares, each where it is written. -/
def Decl.declaredNameDecls : Decl → List Name
  | .type t => [t.name]
  | .value v => [v.name]
  | .fn f => [f.name]
  | .platform p => p.name :: p.types.map (·.2.name)
  | _ => []

/-- Each name a file's imports take, with its import and the file it is taken
from, for the files the program has. -/
def Program.taken (p : Program) (f : File) : List (Import × Name × File) :=
  f.imports.flatMap fun i =>
    if i.takesSource then
      match p.deps.lookup i.module with
      | none => []
      | some g => i.names.map fun n => (i, n, g)
    else i.names.map fun n => (i, n, { decls := [] })

/-- Whether a file gives a name: declares it, as one another file may take. -/
def gives (module : String) (g : File) (n : String) : Bool :=
  (module == appendModule && isListExport n) || (module == setModule && isSetExport n) || (module == mapModule && n == getMapItemName) || (g.decls.filterMap Decl.exportName?).contains n

/-- The names a file declares, each where it is written. -/
def ownSeen (f : File) : List (String × Position) :=
  (f.decls.flatMap Decl.declaredNameDecls).map fun n => (n.text, n.position)

/-- The names the other files of a file's program declare, each at the file's
import that brings it. -/
def Program.depNames (p : Program) (f : File) : List Name :=
  let primitive := f.imports.flatMap fun i =>
    i.names.filter fun n =>
      (i.module == appendModule && isListExport n.text) ||
      (i.module == setModule && isSetExport n.text) ||
      (i.module == mapModule && n.text == getMapItemName)
  primitive ++ ((p.reach f).flatMap fun (key, g) =>
    let at_ := ((p.importOf? f key).bind (·.path.head?)).map (·.position) |>.getD f.endsAt
    (g.decls.flatMap Decl.declaredNames).map fun n => ⟨n, at_⟩)

/-- The top-level names a file uses: by name, or through a type or platform. -/
def Program.owners (p : Program) (f : File) : List String :=
  let combined := p.combined f
  let uses := (f.decls.flatMap (Decl.uses combined)) ++
    (f.decls.flatMap fun | .test t => t.bodyUses combined | _ => [])
  (uses.filterMap Use.owner).eraseDups

/-- The platform of the program that declares a type, if one does. -/
def Program.platformOf (p : Program) (f : File) (n : String) : Option String :=
  ((p.reach f).flatMap (·.2.decls)).findSome? fun
    | .platform pd => if pd.types.any (·.2.name.text == n) then some pd.name.text else none
    | _ => none

/-- Whether a file sees a name: it declares it, imports it, or imports the platform
that declares it. -/
def Program.visible (p : Program) (f : File) (n : String) : Bool :=
  let imported := (p.taken f).map (·.2.1.text)
  (f.decls.flatMap Decl.declaredNames).contains n || builtinNames.contains n ||
    imported.contains n || (p.platformOf f n).any imported.contains

/-- Whether another file of the program declares a name. -/
def Program.elsewhere (p : Program) (f : File) (n : String) : Bool :=
  ((p.reach f).flatMap (·.2.decls.flatMap Decl.declaredNames)).contains n

/-- Whether a file uses a name it imports: by name, or through a platform's type. -/
def Program.uses (p : Program) (f : File) (n : String) : Bool :=
  let owners := p.owners f
  owners.contains n || (owners.filterMap (p.platformOf f)).contains n

-- #region valid-imports
/-- A file's imports in its program (notebook: reference/imports): each name taken
is one its file gives (I2); no name is taken twice, nor taken and declared here
(I3); no name is declared in two of the other files, nor in one of them and here
but for one taken (I3); each name used from another file is seen here (I4); and
each name taken is used (U14). -/
def ValidImports (p : Program) (f : File) : Prop :=
  (∀ x ∈ p.taken f, gives x.1.module x.2.2 x.2.1.text = true) ∧
    (((p.taken f).map (·.2.1)).map (·.text)).Nodup ∧
    (∀ n ∈ (p.taken f).map (·.2.1), ∀ s ∈ ownSeen f, s.1 ≠ n.text) ∧
    ((p.depNames f).map (·.text)).Nodup ∧
    (∀ n ∈ p.depNames f, ∀ s ∈ (ownSeen f).filter (fun s => !((p.taken f).any (·.2.1.text == s.1))),
      s.1 ≠ n.text) ∧
    (∀ n ∈ p.owners f, p.elsewhere f n = true → p.visible f n = true) ∧
    (∀ x ∈ p.taken f, p.uses f x.2.1.text = true ∨ gives x.1.module x.2.2 x.2.1.text = false)
-- #endregion valid-imports

/-- The errors in a file's imports, in the program, in order: I2, I3, I4, U14. -/
def Program.importErrors (p : Program) (f : File) : List Error :=
  let taken := p.taken f
  let i2 := taken.filterMap fun (i, n, g) =>
    if gives i.module g n.text then none
    else some (errorAtName .I2
      (if (g.decls.flatMap Decl.declaredNames).contains n.text then
        s!"`{n.text}` in `{i.module}` is an entry point or a type's function, so no other file takes it"
       else s!"`{i.module}` declares no `{n.text}`")
      s!"take a type, a value, a function or a platform `{i.module}` declares" n)
  let i3 := (walk id (fun _ => []) .I3 "import" (ownSeen f) (taken.map (·.2.1))).map (fun e =>
      { e with
        message := e.message.replace "is already declared at" "is already taken, or declared, at"
        fix := "take each name once, and not one this file declares" }) ++
    (walk id (fun _ => []) .I3 "declaration"
      ((ownSeen f).filter fun s => !(taken.any (·.2.1.text == s.1))) (p.depNames f)).map (fun e =>
      { e with
        message := s!"{e.message.replace "is already declared at" "is declared in a file this import brings, and at"}"
        fix := "names are unique across a program until there are namespaces: rename one" })
  let occurrences := (File.occurrences (p.combined f)).filter (·.name.position.line != 0)
  let i4 := (p.owners f).filterMap fun n =>
    if p.elsewhere f n && !p.visible f n then
      let at_ := (occurrences.find? (·.name.text == n)).map (·.name) |>.getD ⟨n, f.endsAt⟩
      some (errorAtName .I4 s!"`{n}` is declared in another file, and this file does not import it"
        s!"import it: `import … \{ {n} }`" at_)
    else none
  let u14 := taken.filterMap fun (i, n, g) =>
    if p.uses f n.text || !gives i.module g n.text then none
    else some (errorAtName .U14 s!"`{n.text}` is imported, but never used" "remove it from the import" n)
  i2 ++ i3 ++ i4 ++ u14

/-- The checker finds no error in a file's imports exactly when they are valid. -/
theorem importErrors_eq_nil_iff (p : Program) (f : File) :
    p.importErrors f = [] ↔ ValidImports p f := by
  have hI2 : ∀ (l : List (Import × Name × File)), (l.filterMap fun (x : Import × Name × File) =>
      if gives x.1.module x.2.2 x.2.1.text then none
      else some (errorAtName .I2
        (if (x.2.2.decls.flatMap Decl.declaredNames).contains x.2.1.text then
          s!"`{x.2.1.text}` in `{x.1.module}` is an entry point or a type's function, so no other file takes it"
         else s!"`{x.1.module}` declares no `{x.2.1.text}`")
        s!"take a type, a value, a function or a platform `{x.1.module}` declares" x.2.1)) = [] ↔
      ∀ x ∈ l, gives x.1.module x.2.2 x.2.1.text = true := by
    intro l
    simp only [List.filterMap_eq_nil_iff]
    apply forall_congr'; intro x; apply forall_congr'; intro _
    cases h : gives x.1.module x.2.2 x.2.1.text <;> simp [h]
  have hI4 : ∀ (l : List String) (g : String → Name), (l.filterMap fun n =>
      if p.elsewhere f n && !p.visible f n then
        some (errorAtName .I4 s!"`{n}` is declared in another file, and this file does not import it"
          s!"import it: `import … \{ {n} }`" (g n))
      else none) = [] ↔ ∀ n ∈ l, p.elsewhere f n = true → p.visible f n = true := by
    intro l g
    simp only [List.filterMap_eq_nil_iff]
    apply forall_congr'; intro n; apply forall_congr'; intro _
    cases h1 : p.elsewhere f n <;> cases h2 : p.visible f n <;> simp [h1, h2]
  have hU14 : ∀ (l : List (Import × Name × File)), (l.filterMap fun (x : Import × Name × File) =>
      if p.uses f x.2.1.text || !gives x.1.module x.2.2 x.2.1.text then none
      else some (errorAtName .U14 s!"`{x.2.1.text}` is imported, but never used" "remove it from the import" x.2.1)) = [] ↔
      ∀ x ∈ l, p.uses f x.2.1.text = true ∨ gives x.1.module x.2.2 x.2.1.text = false := by
    intro l
    simp only [List.filterMap_eq_nil_iff]
    apply forall_congr'; intro x; apply forall_congr'; intro _
    cases h1 : p.uses f x.2.1.text <;> cases h2 : gives x.1.module x.2.2 x.2.1.text <;> simp [h1, h2]
  unfold Program.importErrors ValidImports
  simp only [List.append_eq_nil_iff, List.map_eq_nil_iff, walk_eq_nil_iff, id, hI2, hI4, hU14, List.not_mem_nil,
    implies_true, true_and, forall_const, and_assoc]


/-- Whether an error is for something nothing uses. -/
def isUnusedError (e : Error) : Bool := e.id.code.startsWith "U"

/-- An imported declaration has no position here. Its own check reports its errors.
Unused declarations are allowed in a library. -/
private def visibleErrors (runTests : Bool) (errors : List Error) : List Error :=
  errors.filter fun e => e.position.line != 0 && e.id != .U13 && (runTests || !isUnusedError e)

/-- Check the file's own declarations and contracts in the context of its imports.
Discard diagnostics owned by dependencies and unused library declarations before
deciding whether to proceed. Only the root file runs its tests. -/
def Program.fileErrors (p : Program) (f : File) (runTests : Bool) : List Error :=
  match (p.importErrors f).filter (fun e => runTests || !isUnusedError e) with
  | [] =>
    let combined := p.combined f
    let errors := match visibleErrors runTests (check combined) with
      | [] => match visibleErrors runTests (verify combined) with
        | [] => if runTests then visibleErrors true (IR.runErrors combined) else []
        | errors => errors
      | errors => errors
    -- A program has an entry point of its own file (U13), not of another's.
    let entryless := !(f.decls.any fun | .fn g => g.entry | _ => false)
    errors.map combined.asWritten ++ (if entryless && runTests then [{
      id := .U13
      message := "the program has no entry point, so nothing in it is used"
      position := f.endsAt
      found := .endOfFile
      fix := "mark a function the platform calls `entry`: `entry fn main(): ExitCode`" }] else [])
  | errors => errors

/-- The errors in a program: each imported file with errors (I5), at the import that
brings it; otherwise the checked file's, its tests run. -/
def Program.errors (p : Program) : List Error :=
  let broken := p.deps.filterMap fun (key, g) =>
    let errors := p.fileErrors g false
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
    if !i.takesSource then .ok deps
    else match fuel with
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
