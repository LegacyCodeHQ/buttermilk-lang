import ButtermilkText.Command

namespace ButtermilkTest.ListAppend

open Buttermilk ButtermilkText

private def library : List (String × String) :=
  [("std.lists", include_str "../../std/lists.bm")]

private def methodSource : String := r#"
import std.lists { appendItem }

type Deck: string
type Decks: list<Deck>

fn (decks: Decks) append(deck: Deck): Decks {
  return appendItem(decks, deck)
}

entry fn copyDecks(source: Decks): Decks {
  return for deck in source with result = [] {
    result.append(deck)
  }
}

test copiesInOrder {
  copyDecks(["focus", "sleep"])
}
"#

#guard (checkCommand "decks.bm" methodSource).exit == 0
#guard (checkCommand "decks.bm"
  (methodSource.replace "type Deck: string" "type Count: int\ntype Deck: string"
    |>.replace "test copiesInOrder" "entry fn keepCount(count: Count): Count { return count }\ntest copiesInOrder")).exit == 0
#guard (checkCommand "decks.bm" (methodSource.replace "import std.lists { appendItem }" "") library).exit != 0

-- An old grant is rejected, and a method with different behavior stays a method call.
#guard (checkCommand "decks.bm"
  (methodSource.replace "type Decks: list<Deck>" "type Decks: list<Deck>\nop Decks: append")
  library).stderr.startsWith "error[O2]"

#guard match parseProgram (methodSource.replace "appendItem(decks, deck)"
    "appendItem(appendItem(decks, deck), deck)") with
  | .ok file =>
    let traces := IR.runTestsIR (IR.lowerSource "decks.bm" file)
    traces.map (fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns [\"focus\", \"focus\", \"sleep\", \"sleep\"]"]
  | .error _ => false

-- A method can use the primitive imported by its own file. Importing that
-- method's type does not give the calling file the primitive.
private def importedMethod : String := r#"
import std.lists { appendItem }
type Deck: string
type Decks: list<Deck>
fn (decks: Decks) append(deck: Deck): Decks {
  return appendItem(decks, deck)
}
"#

private def caller : String := r#"
import decks { Deck, Decks }

entry fn save(decks: Decks, deck: Deck): Decks {
  return decks.append(deck)
}
"#

#guard (checkCommand "caller.bm" caller (("decks", importedMethod) :: library)).exit == 0
#guard (checkCommand "caller.bm" (caller.replace "decks.append(deck)" "appendItem(decks, deck)")
  (("decks", importedMethod) :: library)).exit != 0

-- A function with the same name in another module cannot capture an intrinsic import.
private def conflictingImport : String :=
  methodSource.replace "import std.lists { appendItem }"
    "import std.lists { appendItem }\nimport other { Label }"

private def otherModule : String :=
  "type Label: string\nfn appendItem(label: Label): Label { return label }\n"

#guard (checkCommand "decks.bm" conflictingImport (("other", otherModule) :: library)).stderr.startsWith "error[I3]"

-- The source has no append grant. The IR still requests one helper for Decks.
#guard match parseProgram methodSource with
  | .ok file =>
    let ir := withAppendHelpers file (IR.lowerSource "decks.bm" file)
    (ir.operations.filter (·.op == .append)).map (·.type) == ["Decks"]
  | .error _ => false

private def source : String := include_str "../../targets/conformance/examples/list_append.bm"

#guard (checkCommand "list_append.bm" source library).exit == 0
#guard (checkCommand "list_append.bm" (source.replace "fn (items: Items) append(item: Item): Items {" "fn (items: Items) add(item: Item): Items {") library).exit != 0
#guard (checkCommand "list_append.bm" (source.replace "empty.append(1)" "empty.append()") library).exit != 0
#guard (checkCommand "list_append.bm" (source.replace "empty.append(1)" "empty.append(\"x\")") library).exit != 0
#guard (checkCommand "list_append.bm"
  (source.replace "type Items: list<Item>" "type Other: int\nlet other: Other = 1\ntype Items: list<Item>"
    |>.replace "empty.append(1)" "empty.append(other)") library).stderr.startsWith "error[O9]"
#guard match parseProgram source with
  | .ok file =>
    let traces := IR.runTestsIR (IR.lowerSource "list_append.bm" file)
    traces.map (fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns [1, 2, 3]", some "  returns [2, 3]", some "  returns 2", some "  returns [1, 2, 3, 5]"]
  | .error _ => false

#guard match parseProgram source with
  | .ok file =>
    let traces := IR.runTestsIR (IR.lowerSource "list_append.bm" file)
    (traces.lookup "appendsWithoutChangingEarlierLists").join ==
      some ["test appendsWithoutChangingEarlierLists", "  keepBothCopies([1])",
        "  Console.print([1, 2, 3])", "  Console.print([1, 2, 3, 4])", "  returns [1, 2, 3, 5]"]
  | .error _ => false

end ButtermilkTest.ListAppend
