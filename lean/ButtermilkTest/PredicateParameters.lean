import ButtermilkText.Command

namespace ButtermilkTest.PredicateParameters

open Buttermilk ButtermilkText

private def source := include_str "../../targets/conformance/examples/predicate_removal.bm"

private def checked (text : String) : Outcome := checkCommand "decks.bm" text

#guard (checked source).exit == 0
#guard (checked (source.replace "fn (deck: Deck)" "fn (deck: DeckId)")).exit != 0
#guard (checked (source.replace "return decks.removeOne(matches)" "return decks.removeOne(requestedId)")).exit != 0

#guard (checked (source.replace "type DeckPredicate: predicate<Deck>"
  "type DeckPredicate: predicate<Deck>\ntype OtherPredicate: predicate<Deck>"
  |>.replace "let matches: DeckPredicate" "let matches: OtherPredicate")).exit != 0

#guard (checked (source.replace "predicate<Deck>" "predicate<Deck> in 0..<2")).exit != 0

private def deckLibrary := (source.splitOn "entry fn deleteInline").headD ""
private def caller := r#"
import deck_library { DeckId, Deck, Decks, DeckPredicate, Deletion }

entry fn deleteSaved(decks: Decks, requestedId: DeckId): Deletion {
  let matches: DeckPredicate = fn (deck: Deck) { deck.id == requestedId }
  return decks.removeOne(matches)
}

test removesSaved {
  deleteSaved([(id = "focus")], "focus")
}
"#

#guard (checkCommand "caller.bm" caller [("deck_library", deckLibrary)]).exit == 0

#guard match parseProgram source with
  | .ok file =>
    let traces := IR.runTestsIR (IR.lowerSource "decks.bm" file)
    traces.map (fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns deckRemoved(removed = (id = \"focus\"), remaining = [(id = \"rest\"), (id = \"focus\")])",
       some "  returns deckRemoved(removed = (id = \"extra\"), remaining = [(id = \"rest\"), (id = \"focus\")])",
       some "  returns deckNotFound",
       some "  returns deckRemoved(removed = (id = \"focus\"), remaining = [(id = \"rest\")])",
       some "  returns deckRemoved(removed = (id = \"focus\"), remaining = [])"]
  | .error _ => false

end ButtermilkTest.PredicateParameters
