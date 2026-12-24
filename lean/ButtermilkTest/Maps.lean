import ButtermilkText
open Buttermilk

private def maps (item : String) : Bool :=
  let source := "import std.lists { appendItem }
type Key: string
type Keys: list<Key>
fn (items: Keys) append(item: Key): Keys { return appendItem(items, item) }
entry fn copy(keys: Keys): Keys {
  return for item in keys with kept = [] {
    kept.append(" ++ item ++ ")
  }
}
"
  let spec := r#"[["maps","copy",["$items"],"$result",["$result"],[["$items","$result","$item","$item",[]]]]]"#
  match ButtermilkText.readProgram source [("std.lists", include_str "../../std/lists.bm")] with
  | .error _ => false
  | .ok p => p.errors.isEmpty && (ButtermilkText.Equations.verify p.forIR spec).isOk

#guard maps "item"
#guard !maps "item).append(item"

private def nested (calls : String) : Bool :=
  let source := "import std.lists { appendItem }
type Key: string
type Keys: list<Key>
type Groups: list<Keys>
fn (items: Keys) append(item: Key): Keys { return appendItem(items, item) }
fn (items: Groups) append(item: Keys): Groups { return appendItem(items, item) }
entry fn copy(groups: Groups): Groups {
  return for group in groups with done = [] {
    let keys: Keys = for key in group with kept = [] {
      kept.append(key)
    }
    done.append(keys)
  }
}
"
  let spec := r#"[["maps","copy",["$groups"],"$done",["$done"],[
    ["$groups","$done","$group","$keys",["$keys"]],
    ["$group","$keys","$key","$key",CALLS]
  ]]]"#.replace "CALLS" calls
  match ButtermilkText.readProgram source [("std.lists", include_str "../../std/lists.bm")] with
  | .error _ => false
  | .ok p => p.errors.isEmpty && (ButtermilkText.Equations.verify p.forIR spec).isOk

#guard nested "[]"
#guard !nested r#"[["Log","record",["$key"]]]"#
