import Buttermilk.LastLookup
import ButtermilkText
open Buttermilk

private def checkLookup (otherwise : String) (field : String := "$children") : Bool :=
  let source := "type Key: string
op Key: ==
type Keys: list<Key>
type Group: (name: Key, children: Keys)
type Groups: list<Group>
type Found: yes | no
fn search(keys: Keys, key: Key): Found {
  return for item in keys with seen = no {
    if item == key {
      yes
    } else {
      seen
    }
  }
}

entry fn lookup(groups: Groups, name: Key, key: Key): Found {
  return for group in groups with found = no {
    let here: Found = search(group.children, key)
    if group.name == name {
      here
    } else {
      " ++ otherwise ++ "
    }
  }
}
"
  match ButtermilkText.readProgram source [] with
  | .error _ => false
  | .ok file => file.errors.isEmpty &&
    (ButtermilkText.Equations.verify file.forIR
      (r#"[["lastLookup","lookup",["","name","$key","children","$children"],"$key","search","yes","no"]]"#.replace "$children" field)).isOk

#guard checkLookup "found"
#guard !checkLookup "no"
#guard !checkLookup "found" "$key"
