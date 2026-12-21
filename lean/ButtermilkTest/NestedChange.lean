import Buttermilk.NestedChange
import ButtermilkText
open Buttermilk

private def scan (fallback : String)
    (cases : String := r#"[["active",true],["idle",false]]"#) : Bool :=
  let source := "type Key: string
op Key: ==
type Flag: active | idle
type Entry: (name: Key, flag: Flag)
type Entries: list<Entry>
type Group: (key: Key, entries: Entries)
type Groups: list<Group>
type Answer: yes | no
fn classify(flag: Flag): Answer {
  return match flag {
    active => yes
    idle => no
  }
}
entry fn search(groups: Groups, key: Key, name: Key): Answer {
  return for group in groups with found = no {
    if group.key == key {
      for entryValue in group.entries with seen = found {
        if entryValue.name == name {
          let next: Answer = classify(entryValue.flag)
          match next {
            yes => yes
            no => " ++ fallback ++ "
          }
        } else {
          seen
        }
      }
    } else {
      found
    }
  }
}
"
  match ButtermilkText.readProgram source [] with
  | .error _ => false
  | .ok file =>
    let spec := r#"[["nestedChange","search",["","key","$key","entries","$children"],
      ["","name","$key","flag","$value"],CASES,"yes","no"]]"#.replace "CASES" cases
    file.errors.isEmpty && (ButtermilkText.Equations.verify file.forIR spec).isOk

#guard scan "seen"
#guard !scan "no"
#guard !scan "seen" r#"[["active",true]]"#
#guard !scan "seen" r#"[["active",true],["active",true]]"#
#guard !scan "seen" r#"[["active",true],["idle",true]]"#
#guard !scan "seen" r#"[["active",true],["other",false]]"#
