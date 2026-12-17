import ButtermilkText.Program

/-!
# Finding the files a program imports

`import shapes` is `shapes.bm` in the checked file's folder, `import a.b` is
`a/b.bm` there, and `import std.lists` is `lists.bm` in the standard library's
folder: `std/`, beside `buttermilk`, or the first `std/` above it, or the folder
`BUTTERMILK_STD` names (notebook: reference/imports).
-/

namespace ButtermilkText

/-- The standard library's folder: `BUTTERMILK_STD`, or the first `std` folder in
the folder of the running program or above it. -/
def stdFolder : IO System.FilePath := do
  if let some dir := ← IO.getEnv "BUTTERMILK_STD" then return dir
  let mut dir := (← IO.appPath).parent.getD "."
  for _ in [0:8] do
    if ← (dir / "std").isDir then return dir / "std"
    dir := dir.parent.getD dir
  return "std"

/-- The path of the file an import names, from the checked file's folder. -/
def importPath (folder std : System.FilePath) (module : String) : System.FilePath :=
  match module.splitOn "." with
  | "std" :: rest => std / ("/".intercalate rest ++ ".bm")
  | parts => folder / ("/".intercalate parts ++ ".bm")

/-- The texts of the files a text imports, directly or not, by the name each is
imported by. A file that cannot be read is left out, for the checker to report
(I1). -/
partial def loadSources (folder : System.FilePath) (text : String) : IO (List (String × String)) := do
  let std ← stdFolder
  let rec go (pending : List String) (acc : List (String × String)) : IO (List (String × String)) := do
    match pending with
    | [] => return acc
    | key :: rest =>
      if acc.any (·.1 == key) then go rest acc
      else
        match ← (IO.FS.readFile (importPath folder std key)).toBaseIO with
        | .ok t => go (rest ++ (importsOf t).map Buttermilk.Import.module) (acc ++ [(key, t)])
        | .error _ => go rest acc
  go ((importsOf text).map Buttermilk.Import.module) []

end ButtermilkText
