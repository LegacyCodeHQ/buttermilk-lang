import ButtermilkText

private def acceptsEquality (spec : String) : Bool :=
  let source := "type Name: string
op Name: ==
type Decision: accept | skip
entry fn choose(a: Name, b: Name, c: Name, d: Name): Decision {
  return if a == b {
    if c == d { accept } else { skip }
  } else { skip }
}
"
  match ButtermilkText.readProgram source [] with
  | .error _ => false
  | .ok p => p.errors.isEmpty && (ButtermilkText.Equations.verify p.forIR spec).isOk

private def pairSpec := r#"[["prove","pair","choose",["$a","$b","$c","$d"],"accept",
  ["==","$a","$b",true],["==","$c","$d",true]]]"#

#guard acceptsEquality pairSpec
#guard !acceptsEquality (pairSpec.replace "true]]]" "false]]]")
#guard acceptsEquality ((pairSpec.replace "true]]]" "false]]]").replace "accept" "skip")
#guard !acceptsEquality (pairSpec.replace "$d\",true" "$b\",true")
#guard !acceptsEquality (pairSpec.replace "true]]]" "true],[\"==\",\"$a\",\"$b\",true]]]")
