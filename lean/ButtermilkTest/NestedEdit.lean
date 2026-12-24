import ButtermilkText
import Buttermilk.NestedEdit
open Buttermilk

private def checks (value other : String) (cell : String := "$x") : Bool :=
  let source := "import std.lists { appendItem }
type Key: string
op Key: ==
type Meta: (id: Key, info: Key)
type Child: (id: Key, value: Key, other: Key)
type Children: list<Child>
fn (items: Children) append(item: Child): Children { return appendItem(items, item) }
type Row: (meta: Meta, children: Children)
type Rows: list<Row>
fn (items: Rows) append(item: Row): Rows { return appendItem(items, item) }
entry fn infoOf(meta: Meta): Key {
  return meta.info
}
entry fn valueOf(child: Child): Key {
  return child.value
}
entry fn otherOf(child: Child): Key {
  return child.other
}
entry fn edit(rows: Rows, path: Key, name: Key, choice: Key): Rows {
  return for row in rows with changed = [] {
    let meta: Meta = row.meta
    if meta.id == path {
      let children: Children = for child in row.children with done = [] {
        if child.id == name {
          done.append((id = child.id, value = " ++ value ++ ", other = " ++ other ++ "))
        } else {
          done.append(child)
        }
      }
      changed.append((meta = meta, children = children))
    } else {
      changed.append(row)
    }
  }
}
"
  let spec := r#"[["nestedEdit","edit",
    ["","meta",["","id","$key","info","$x"],"children","$children"],
    ["","id","$key","value","$value","other","CELL"]]]"#.replace "CELL" cell
  match ButtermilkText.readProgram source [("std.lists", include_str "../../std/lists.bm")] with
  | .error _ => false
  | .ok file => file.errors.isEmpty && (ButtermilkText.Equations.verify file.forIR spec).isOk

#guard checks "choice" "child.other"
#guard !checks "child.value" "choice"
#guard !checks "choice" "meta.info"
#guard !checks "choice" "child.other" "$value"
#guard !checks "choice" "child.other" "constant"
