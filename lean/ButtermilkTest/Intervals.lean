import ButtermilkText

private def checks (spec : String) : Bool :=
  let source := "type Minute: int in 0..<4
op Minute: <, <=
type Answer: yes | no
entry fn before(x: Minute, y: Minute): Answer {
  return if x < y {
    yes
  } else {
    no
  }
}
entry fn by(x: Minute, y: Minute): Answer {
  return if x <= y {
    yes
  } else {
    no
  }
}
"
  match ButtermilkText.readProgram source [] with
  | .error _ => false
  | .ok file => file.errors.isEmpty && (ButtermilkText.Equations.verify file.forIR spec).isOk

#guard checks r#"[["table","before",[1],[[2,"no"],[4,"yes"]]]]"#
#guard !checks r#"[["table","before",[1],[[1,"no"],[4,"yes"]]]]"#
#guard !checks r#"[["table","before",[1],[[2,"no"],[2,"yes"]]]]"#
#guard checks r#"[["prove","strict","before",["$x","$y"],"yes",["<","$x","$y",true]]]"#
#guard checks r#"[["prove","inclusive","by",["$x","$y"],"no",["<=","$x","$y",false]]]"#
#guard !checks r#"[["prove","wrong","by",["$x","$y"],"yes",["<","$x","$y",true]]]"#
#guard !checks r#"[["prove","wrong","before",["$x","$y"],"yes",["<","$y","$x",true]]]"#
