import ButtermilkText
open Buttermilk

private def maps (item : String) : Bool :=
  let source := "type Key: string
type Keys: list<Key>
op Keys: append
entry fn copy(keys: Keys): Keys {
  return for item in keys with kept = [] {
    kept.append(" ++ item ++ ")
  }
}
"
  let spec := r#"[["maps","copy",["$items"],"$result",["$result"],[["$items","$result","$item","$item",[]]]]]"#
  match ButtermilkText.readProgram source [] with
  | .error _ => false
  | .ok p => p.errors.isEmpty && (ButtermilkText.Equations.verify p.forIR spec).isOk

#guard maps "item"
#guard !maps "item).append(item"

private def nested (calls : String) : Bool :=
  let source := "type Key: string
type Keys: list<Key>
type Groups: list<Keys>
op Keys: append
op Groups: append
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
  match ButtermilkText.readProgram source [] with
  | .error _ => false
  | .ok p => p.errors.isEmpty && (ButtermilkText.Equations.verify p.forIR spec).isOk

#guard nested "[]"
#guard !nested r#"[["Log","record",["$key"]]]"#
