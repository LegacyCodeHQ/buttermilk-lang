import ButtermilkText

private def acceptsFold (spec : String) : Bool :=
  let source := "type Name: string
type Names: list<Name>
op Names: append
type Groups: list<Names>
entry fn flatten(groups: Groups): Names {
  return for group in groups with all = [] {
    for name in group with names = all {
      names.append(name)
    }
  }
}
"
  match ButtermilkText.readProgram source [] with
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
