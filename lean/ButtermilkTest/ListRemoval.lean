import ButtermilkText.Command

namespace ButtermilkTest.ListRemoval

open Buttermilk ButtermilkText

private def source : String := r#"
import std.lists { removeOne, removeAll }

type Deck: string
op Deck: ==
type Decks: list<Deck>
type DeckRemoval: deckNotDownloaded | decksRemoved(remaining: Decks)

fn (decks: Decks) removeDeck(requested: Deck): DeckRemoval {
  return removeOne(decks, fn (deck: Deck) { deck == requested }) {
    noMatch => deckNotDownloaded
    matched(remaining) => decksRemoved(remaining = remaining)
  }
}

fn (decks: Decks) removeMatchingDecks(requested: Deck): DeckRemoval {
  let selected: Deck = requested
  return removeAll(decks, fn (deck: Deck) { deck == selected or deck == "extra" }) {
    matched(remaining) => { let retained: Decks = remaining decksRemoved(remaining = retained) }
    noMatch => deckNotDownloaded
  }
}

entry fn first(source: Decks, requested: Deck): DeckRemoval {
  return source.removeDeck(requested)
}

entry fn every(source: Decks, requested: Deck): DeckRemoval {
  return source.removeMatchingDecks(requested)
}

test firstMatch { first(["work", "rest", "work"], "work") }
test everyMatch { every(["work", "rest", "extra", "work"], "work") }
test noMatch { first(["rest"], "work") }
test empty { every([], "work") }
test lastMatch { first(["work"], "work") }
"#

private def checked (text : String) : Outcome := checkCommand "decks.bm" text

#guard (checked source).exit == 0
#guard (checked (source.replace "fn (decks: Decks) removeDeck(requested: Deck)"
  "fn removeDeck(decks: Decks, requested: Deck)" |>.replace "source.removeDeck(requested)" "removeDeck(source, requested)")).exit != 0
#guard (checked (source.replace "removeOne(decks, fn" "removeOne(alternate, fn"
  |>.replace "removeDeck(requested: Deck)" "removeDeck(requested: Deck, alternate: Decks)"
  |>.replace "source.removeDeck(requested)" "source.removeDeck(requested, source)")).exit != 0
#guard (checked (source.replace "fn (deck: Deck)" "fn (deck: Decks)")).exit != 0
#guard (checked (source.replace "{ removeOne, removeAll }" "{ removeAll }")).exit != 0
#guard (checked (source.replace "remaining: Decks" "remaining: Deck")).exit != 0
#guard (checked (source.replace "list<Deck>" "list<Deck>+")).exit != 0
#guard (checked (source.replace "noMatch => deckNotDownloaded
    matched" "matched")).exit != 0
#guard (checked (source.replace "noMatch => deckNotDownloaded
    matched" "noMatch => deckNotDownloaded
    noMatch")).exit != 0
#guard (checked (source.replace
  "}) {
    noMatch => deckNotDownloaded
    matched(remaining) => decksRemoved(remaining = remaining)
  }"
  "})")).exit != 0

#guard match parseProgram source with
  | .ok file =>
    let traces := IR.runTestsIR (IR.lowerSource "decks.bm" file)
    traces.map (fun (_, trace) => trace.bind List.getLast?) ==
      [some r#"  returns decksRemoved(remaining = ["rest", "work"])"#,
       some r#"  returns decksRemoved(remaining = ["rest"])"#,
       some "  returns deckNotDownloaded",
       some "  returns deckNotDownloaded",
       some "  returns decksRemoved(remaining = [])"]
  | .error _ => false

end ButtermilkTest.ListRemoval
