import ButtermilkText.Command

namespace ButtermilkTest.ListRemoval

open Buttermilk ButtermilkText

private def source : String := r#"
import std.lists { removeOne, removeAll }

type Deck: string
type Decks: list<Deck>
type DeckRemoval: (removed: Decks, remaining: Decks)
op Deck: ==

fn (decks: Decks) removeOne(requested: Deck): DeckRemoval {
  return removeOne(decks, fn (deck: Deck) { deck == requested })
}

fn (decks: Decks) removeAll(requested: Deck): DeckRemoval {
  let selected: Deck = requested
  return removeAll(decks, fn (deck: Deck) { deck == selected or deck == "extra" })
}

entry fn first(source: Decks, requested: Deck): DeckRemoval {
  return source.removeOne(requested)
}

entry fn every(source: Decks, requested: Deck): DeckRemoval {
  return source.removeAll(requested)
}

test firstMatch { first(["work", "rest", "work"], "work") }
test everyMatch { every(["work", "rest", "extra", "work"], "work") }
test noMatch { first(["rest"], "work") }
test empty { every([], "work") }
"#

private def checked (text : String) : Outcome := checkCommand "decks.bm" text

#guard (checked source).exit == 0
#guard (checked (source ++ r#"
entry fn emptyInput(requested: Deck): DeckRemoval {
  return removeOne([], fn (deck: Deck) { deck == requested })
}
test literalList { emptyInput("work") }
"#)).exit == 0
#guard (checked (source.replace "fn (deck: Deck)" "fn (deck: Decks)")).exit != 0
#guard (checked (source.replace "{ removeOne, removeAll }" "{ removeAll }")).exit != 0
#guard (checked (source.replace "remaining: Decks" "remaining: Deck")).exit != 0
#guard (checked (source.replace "list<Deck>" "list<Deck>+")).exit != 0

#guard (checked (source.replace "deck == requested" "deck")).stderr.startsWith "error[P34]"
#guard (checked (source.replace "deck == requested"
  "if deck == requested { Console.print(deck) deck } else { requested } == requested")).stderr.startsWith "error[P6]"

#guard match parseProgram source with
  | .ok file =>
    let traces := IR.runTestsIR (IR.lowerSource "decks.bm" file)
    traces.map (fun (_, trace) => trace.bind List.getLast?) ==
      [some "  returns (removed = [\"work\"], remaining = [\"rest\", \"work\"])",
       some "  returns (removed = [\"work\", \"extra\", \"work\"], remaining = [\"rest\"])",
       some "  returns (removed = [], remaining = [\"rest\"])",
       some "  returns (removed = [], remaining = [])"]
  | .error _ => false

end ButtermilkTest.ListRemoval
