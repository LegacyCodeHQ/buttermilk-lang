import ButtermilkText
open Buttermilk

private def edits (hit : String) (update : Bool) : Bool :=
  let source := "import std.lists { appendItem }
type Key: string
op Key: ==
type Keys: list<Key>
fn (items: Keys) append(item: Key): Keys { return appendItem(items, item) }
entry fn edit(keys: Keys, key: Key" ++ (if update then ", choice: Key" else "") ++ "): Keys {
  return for item in keys with kept = [] {
    if item == key {
      " ++ hit ++ "
    } else {
      kept.append(item)
    }
  }
}
"
  let spec := if update then r#"[["update","edit","$key","$choice"]]"#
              else r#"[["filter","edit","$key"]]"#
  match ButtermilkText.readProgram source [("std.lists", include_str "../../std/lists.bm")] with
  | .error _ => false
  | .ok p => p.errors.isEmpty && (ButtermilkText.Equations.verify p.forIR spec).isOk

#guard edits "kept" false
#guard !edits "kept.append(item)" false
#guard edits "kept.append(choice)" true
#guard !edits "kept.append(item)" true
