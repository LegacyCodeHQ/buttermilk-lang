import ButtermilkText

private def acceptsFold (spec : String) : Bool :=
  let source := "import std.lists { appendItem }
type Name: string
type Names: list<Name>
fn (items: Names) append(item: Name): Names { return appendItem(items, item) }
type Groups: list<Names>
entry fn flatten(groups: Groups): Names {
  return for group in groups with all = [] {
    for name in group with names = all {
      names.append(name)
    }
  }
}
"
  match ButtermilkText.readProgram source [("std.lists", include_str "../../std/lists.bm")] with
  | .error _ => false
  | .ok p => p.errors.isEmpty && (ButtermilkText.Equations.verify p.forIR spec).isOk

private def folds := r#"[["folds","flatten",["$groups"],"$flat",["all"],[
 ["all","$groups",[],"$flat",[["$group","$prefix","$more",["names"]]]],
 ["names","$group","$prefix","$more",[["$name","$a","$b",[],["append","$a","$name","$b"]]]]
]]]"#

#guard acceptsFold folds
#guard !acceptsFold (folds.replace "names\",\"$group\",\"$prefix" "names\",\"$group\",\"$other")
#guard !acceptsFold (folds.replace "append\",\"$a" "append\",\"$other")
#guard !acceptsFold (folds.replace "[\"names\"]" "[]")
