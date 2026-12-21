import ButtermilkText

private def accepts (spec : String) : Bool :=
  let source := "type Time: long
op Time: +, <=
type Flag: ready | pending
type Flags: list<Flag>
op Flags: append
entry fn due(start: Time, clock: Time): Flag {
  return if start + 60 <= clock {
    ready
  } else {
    pending
  }
}
entry fn copy(rows: Flags): Flags {
  return for row in rows with acc = [] {
    acc.append(row)
  }
}
"
  match ButtermilkText.readProgram source [] with
  | .error _ => false
  | .ok file => file.errors.isEmpty && (ButtermilkText.Equations.verify file.forIR spec).isOk

#guard accepts r#"[["deadline","due",["$start","$clock"],60,"ready","pending"]]"#
#guard !accepts r#"[["deadline","due",["$start","$clock"],59,"ready","pending"]]"#
#guard !accepts r#"[["deadline","due",["$clock","$start"],60,"ready","pending"]]"#
#guard accepts r#"[["collect","copy",["$rows"],"$rows",[],[["$row",["$row"]]]]]"#
#guard !accepts r#"[["collect","copy",["$rows"],"$rows",[],[["$row",[]]]]]"#
#guard !accepts r#"[["collect","copy",["$rows"],"$rows",[],[]]]"#
