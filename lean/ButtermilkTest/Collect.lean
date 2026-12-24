import ButtermilkText

private def accepts (spec : String) : Bool :=
  let source := "import std.lists { appendItem }
type Time: long
op Time: +, <=
type Flag: ready | pending
type Flags: list<Flag>
fn (items: Flags) append(item: Flag): Flags { return appendItem(items, item) }
fn due(start: Time, clock: Time): Flag {
  return if start + 60 <= clock {
    ready
  } else {
    pending
  }
}
entry fn safe(start: Time, clock: Time): Flag {
  return if start <= 9223372036854775747 {
    due(start, clock)
  } else {
    pending
  }
}
type SomeFlags: list<Flag>+
fn (items: SomeFlags) append(item: Flag): SomeFlags { return appendItem(items, item) }
type Batch: empty | full(values: SomeFlags)
fn gather(rows: Flags, seed: Batch): Batch {
  return for row in rows with acc = seed {
    match acc {
      empty => full(values = [row])
      full => full(values = acc.values.append(row))
    }
  }
}
type Group: (rows: Flags)
type Groups: list<Group>
entry fn groups(all: Groups): Batch {
  return for group in all with acc = empty {
    gather(group.rows, acc)
  }
}
entry fn copy(rows: Flags): Flags {
  return for row in rows with acc = [] {
    acc.append(row)
  }
}
"
  match ButtermilkText.readProgram source [("std.lists", include_str "../../std/lists.bm")] with
  | .error _ => false
  | .ok file => file.errors.isEmpty && (ButtermilkText.Equations.verify file.forIR spec).isOk

#guard accepts r#"[["deadline","due",["$start","$clock"],60,"ready","pending"]]"#
#guard !accepts r#"[["deadline","due",["$start","$clock"],59,"ready","pending"]]"#
#guard !accepts r#"[["deadline","due",["$clock","$start"],60,"ready","pending"]]"#
#guard accepts r#"[["collect","copy",["$rows"],"$rows",[],[["$row",["$row"]]]]]"#
#guard !accepts r#"[["collect","copy",["$rows"],"$rows",[],[["$row",[]]]]]"#
#guard !accepts r#"[["collect","copy",["$rows"],"$rows",[],[]]]"#

#guard accepts r#"[["safeDeadline","safe",["$start","$clock"],60,"ready","pending"]]"#
#guard !accepts r#"[["safeDeadline","due",["$start","$clock"],60,"ready","pending"]]"#
#guard accepts r#"[["batch","gather",["$rows","$seed"],"$rows","$seed","empty","full","values",[["$row",["$row"]]]]]"#
#guard !accepts r#"[["batch","gather",["$rows","$seed"],"$rows","$seed","empty","full","values",[["$row",[]]]]]"#

private def groupsSpec := r#"[["batch","groups",["$all"],"$all","empty","empty","full","values",
  [[["","rows","$rows"],"group",["given","gather",["$rows","$before"],"$after"]]]]]"#
#guard accepts groupsSpec
#guard !accepts (groupsSpec.replace "$before" "empty")
#guard !accepts (groupsSpec.replace "$after" "$before")
#guard !accepts (groupsSpec.replace "empty" "full")
#guard !accepts r#"[["safeDeadline","safe",["$start","$clock"],59,"ready","pending"]]"#
