import ButtermilkText.Command

namespace ButtermilkText

/-- The snapshot folder of a program, next to it. -/
def snapshotPath (path : String) : System.FilePath :=
  ((System.FilePath.mk path).parent.getD ".") / snapshotFolder ((System.FilePath.mk path).fileName.getD path)

/-- The snapshot files in a folder, by test, when the folder exists. -/
def readSnapshots (folder : System.FilePath) : IO (Option (List (String × String))) := do
  match ← (folder.readDir).toBaseIO with
  | .error _ => pure none
  | .ok entries =>
    let mut kept := []
    for entry in entries do
      if entry.path.extension == some "snapshot" then
        if let some test := entry.path.fileStem then
          kept := kept ++ [(test, ← IO.FS.readFile entry.path)]
    pure (some (kept.mergeSort fun a b => a.1 ≤ b.1))

end ButtermilkText
