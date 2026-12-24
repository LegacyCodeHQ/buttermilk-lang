import Buttermilk.KeyedUniquenessClaim
import ButtermilkTest.Verification

namespace ButtermilkTest.KeyedUniquenessClaim

open Buttermilk ButtermilkText Verification.KeyedUniquenessClaim

private def counter (last : String) : String :=
  "import std.lists { appendItem } type Key: int op Key: == type Row: (id: Key, other: Key) type Rows: list<Row> " ++
  "type Counted: zero | one | many " ++
  "fn count(rows: Rows, target: Key): Counted { " ++
  "return for row in rows with total = zero { if row.id == target { " ++
  "match total { zero => one one => many many => " ++ last ++ " } " ++
  "} else { total } } } " ++
  "entry fn run(rows: Rows, key: Key): Counted { return count(rows, key) }"

private def counterRecognized (last : String) : Bool :=
  match parseProgram (counter last) with
  | .error _ => false
  | .ok file => (file.fnNamed? "count").any fun fn => (countFor file fn).isSome

#guard counterRecognized "many"
#guard !counterRecognized "one"


private def invariant (multiple : String) : String :=
  (counter "many").replace "entry fn run(rows: Rows, key: Key): Counted { return count(rows, key) }" "" ++
  "type Status: safe | repeated " ++
  "entry fn exclusive(rows: Rows): Status { return for row in rows with verdict = safe { " ++
  "let seen: Counted = count(rows, row.id) " ++
  "match seen { zero => verdict one => verdict many => " ++ multiple ++ " } } }"

private def invariantRecognized (multiple : String) : Bool :=
  match parseProgram (invariant multiple) with
  | .error _ => false
  | .ok file => (file.fnNamed? "exclusive").any fun fn => (uniqueFor file fn).isSome

#guard invariantRecognized "repeated"
#guard !invariantRecognized "verdict"


private def preservation (pickupMatch decisionKey returnedRow repeated : String) : String :=
  invariant repeated ++
  "type Pickup: collect | busy fn (items: Rows) append(item: Row): Rows { return appendItem(items, item) } " ++
  "fn decide(rows: Rows, target: Key): Pickup " ++
  "ensures result != collect for row in rows when row.id == target " ++
  "{ return for row in rows with status = collect { " ++
  "if " ++ pickupMatch ++ " { busy } else { status } } } " ++
  "fn pickup(rows: Rows, request: Row): Rows " ++
  "ensures exclusive(result) == safe when exclusive(rows) == safe " ++
  "{ let decision: Pickup = decide(rows, " ++ decisionKey ++ ") " ++
  "return match decision { collect => rows.append((id = request.id, other = request.other)) busy => rows } } " ++
  "fn release(rows: Rows, key: Key): Rows " ++
  "ensures exclusive(result) == safe when exclusive(rows) == safe " ++
  "{ return for row in rows with kept = [] { if row.id == key { kept } else { " ++ returnedRow ++ " } } } " ++
  "entry fn take(rows: Rows, request: Row): Rows { return pickup(rows, request) } " ++
  "entry fn giveBack(rows: Rows, key: Key): Rows { return release(rows, key) }"

#guard Verification.ids (preservation "row.id == target" "request.id" "kept.append(row)" "repeated") == []
#guard Verification.ids (preservation "row.id == target" "request.other" "kept.append(row)" "repeated") == ["K5"]
#guard Verification.ids (preservation "row.id == target" "request.id" "kept.append(row).append(row)" "repeated") == ["K5"]
#guard Verification.ids ((preservation "row.id == target" "request.id" "kept.append(row)" "verdict").replace
  "zero => verdict one => verdict many => verdict" "zero => repeated one => verdict many => verdict") == ["K5", "K5"]
#guard Verification.ids ((preservation "row.id != target" "request.id" "kept.append(row)" "repeated").replace
  "op Key: ==" "op Key: ==, !=") == ["K5", "K5"]

end ButtermilkTest.KeyedUniquenessClaim
