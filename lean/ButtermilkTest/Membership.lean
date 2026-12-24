import Buttermilk.Membership
import ButtermilkText
open Buttermilk

private def checks (otherwise : String) (pattern : String := "$key") : Bool :=
  let source := "type Key: string
op Key: ==
type Keys: list<Key>
type Found: yes | no
entry fn search(keys: Keys, key: Key): Found {
  return for item in keys with seen = no {
    if item == key {
      yes
    } else {
      " ++ otherwise ++ "
    }
  }
}
"
  match ButtermilkText.readProgram source [] with
  | .error _ => false
  | .ok p => p.errors.isEmpty &&
    (ButtermilkText.Equations.verify p.forIR
      (r#"[["membership","search","$key","yes","no"]]"#.replace "$key" pattern)).isOk

#guard checks "seen"
#guard !checks "no"
#guard !checks "seen" "$other"
#guard !checks "seen" "literal"

private def extendsList (spec : String) : Bool :=
  let source := "import std.lists { appendItem }
type Item: int
type Items: list<Item>
fn (items: Items) append(item: Item): Items { return appendItem(items, item) }
entry fn extend(xs: Items, x: Item): Items {
  return xs.append(x)
}
"
  match ButtermilkText.readProgram source [("std.lists", include_str "../../std/lists.bm")] with
  | .error _ => false
  | .ok p => p.errors.isEmpty && (ButtermilkText.Equations.verify p.forIR spec).isOk

#guard extendsList r#"[["prove","append","extend",["$xs","$x"],"$out",["append","$xs","$x","$out"]]]"#
#guard !extendsList r#"[["prove","wrong","extend",["$xs","$x"],"$out",["append","$xs","$y","$out"]]]"#
#guard !extendsList r#"[["prove","wrong","extend",["$xs","$x"],"$out",["append","$ys","$x","$out"]]]"#
