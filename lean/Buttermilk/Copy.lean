import Buttermilk.Valid
import Buttermilk.Error

/-!
# Copying a value with some parts changed

`(m with day = 12)` is a value with every part of `m`, but `day`. `File.resolve` writes
it as the value it stands for, `(name = m.name, day = 12)`, so the checker, the
verifier, the evaluator and the IR each see a value with parts. A copy that breaks V6
is left as written, for the checker to refuse. Both ask `copyError?`, so one always
refuses what the other leaves (notebook: reference/values#copying-with-changes).

The reader gives a copy as a call named `with` on the value copied, whose one argument
holds the parts given. `with` is a keyword, so no function has that name.
-/

namespace Buttermilk

/-- Each replacement names a declared part, and each name is given once. -/
private def copiedPartError? (type : String) (all : List PartDecl) :
    List (Name × Value) → List String → Option Error
  | [], _ => none
  | (given, _) :: fields, seen =>
    let error := fun message fix => some {
      id := .V6, message, position := given.position, found := .text given.text, fix : Error }
    if seen.contains given.text then
      error s!"`{given.text}` is given twice" "give each part at most once"
    else if all.any (·.name.text == given.text) then
      copiedPartError? type all fields (given.text :: seen)
    else
      error s!"`{type}` has no part `{given.text}`"
        s!"one of its parts: {", ".intercalate (all.map (·.name.text))}"

/-- Whether the replacements already follow declaration order. -/
def copyInOrder (parts : List PartDecl) (fields : List (Name × Value)) : Bool :=
  let written := fields.map (·.1.text)
  (parts.map (·.name.text)).filter written.contains == written

/-- Why a copy of `head.path` with these parts is not a value of the type `expected`
(V6), if it is not: the value copied is of that type, which has parts, and the copy
changes some of them and keeps others. -/
def copyError? (file : File) (scope : ValueScope) (expected : String) (head : Name)
    (path : List Name) (fields : List (Name × Value)) : Option Error :=
  let written := ".".intercalate ((head :: path).map (·.text))
  let error := fun message fix => some {
    id := .V6, message, position := head.position, found := .text written, fix : Error }
  match scope.follow file head path with
  | none => error s!"`{written}` is not a declared value, or a part of one" "a name, or a part of one"
  | some type =>
    match file.typeNamed? type with
    | some { body := .parts parts, .. } =>
      if type != expected then
        error s!"`{written}` has type `{type}`, but `{expected}` is expected here" s!"a value of `{expected}`"
      else (copiedPartError? type parts fields []).orElse fun _ =>
        if fields.length == parts.length then
          error s!"every part of `{written}` is changed, so nothing is copied"
            "the parts alone, without the name and `with`"
        else none
    | _ => error s!"`{type}` has no parts to change" "a value whose type has parts"

/-- The parts of a copy, in the declared order: each as given, or as `head.path` has it. -/
def copiedParts (parts : List PartDecl) (head : Name) (path : List Name)
    (fields : List (Name × Value)) : List (Name × Value) :=
  parts.map fun part =>
    match fields.find? (·.1.text == part.name.text) with
    | some given => given
    | none =>
      let name : Name := ⟨part.name.text, head.position⟩
      (name, .path head (path ++ [name]))

end Buttermilk
