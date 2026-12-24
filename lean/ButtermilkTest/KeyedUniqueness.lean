import Buttermilk.KeyedUniqueness
import ButtermilkText

namespace ButtermilkTest.KeyedUniqueness

open Buttermilk ButtermilkText Buttermilk.KeyedUniqueness

private def Row := Nat × Nat

private def item (row : Row) : Nat := row.1

example (loans : List Row) (newLoan : Row) (valid : Unique item loans)
    (fresh : ∀ old ∈ loans, item old ≠ item newLoan) :
    Unique item (loans ++ [newLoan]) :=
  append_fresh valid fresh

example (loans returned : List Row) (valid : Unique item loans)
    (kept : List.Sublist returned loans) : Unique item returned :=
  of_sublist valid kept

example (loans : List Row) (select : Row → Bool) (valid : Unique item loans) :
    Unique item (loans.filter select) :=
  of_sublist valid List.filter_sublist

example : ¬ Unique item [(1, 10), (1, 20)] := by decide
example : ¬ Unique item [(1, 10), (1, 10)] := by decide
example : ¬ List.Sublist ([(1, 10), (1, 10)] : List Row) [(1, 10)] := by
  intro kept
  have bounded := kept.length_le
  change 2 ≤ 1 at bounded
  omega

end ButtermilkTest.KeyedUniqueness


namespace ButtermilkTest.KeyedUniqueness

open Buttermilk ButtermilkText KeyedUniqueness

private def retention (leaf : String) : String :=
  "import std.lists { appendItem } type Key: int op Key: == type Row: (key: Key) type Rows: list<Row> fn (items: Rows) append(item: Row): Rows { return appendItem(items, item) } " ++
  "fn discard(rows: Rows, key: Key): Rows { return for row in rows with kept = [] { " ++
  "if row.key == key { kept } else { " ++ leaf ++ " } } } " ++
  "entry fn run(rows: Rows, key: Key): Rows { return discard(rows, key) }"

private def recognizes (leaf : String) : Bool :=
  match parseProgram (retention leaf) with
  | .ok file => (file.fnNamed? "discard").any fun f => (filterInput file f).isSome
  | .error _ => false

#guard recognizes "kept.append(row)"
#guard (parseProgram (retention "kept.append(row).append(row)")).isOk
#guard !recognizes "kept.append(row).append(row)"

private def acquisition (onAccepted onRefused : String) : String :=
  "import std.lists { appendItem } type Key: int type Row: (key: Key) type Rows: list<Row> fn (items: Rows) append(item: Row): Rows { return appendItem(items, item) } " ++
  "type Decision: collect | refuse " ++
  "fn add(rows: Rows, row: Row, allowed: Decision): Rows { let choice: Decision = allowed " ++
  "return match choice { collect => " ++ onAccepted ++ " refuse => " ++ onRefused ++ " } } " ++
  "entry fn run(rows: Rows, row: Row, allowed: Decision): Rows { return add(rows, row, allowed) }"

private def recognizesAppend (onAccepted onRefused : String) : Bool :=
  match parseProgram (acquisition onAccepted onRefused) with
  | .ok file => (file.fnNamed? "add").any fun f => selectsAppend file f "rows" "collect"
  | .error _ => false

#guard recognizesAppend "rows.append(row)" "rows"
#guard (parseProgram (acquisition "rows.append(row).append(row)" "rows")).isOk
#guard !recognizesAppend "rows.append(row).append(row)" "rows"
#guard !recognizesAppend "rows.append(row)" "rows.append(row)"

private def evaluateFold (rows : List Result) : Option Result := do
  let file ← (parseProgram ("import std.lists { appendItem } type Key: int type Row: (key: Key) type Rows: list<Row> fn (items: Rows) append(item: Row): Rows { return appendItem(items, item) } " ++
    "fn copy(rows: Rows): Rows { return for row in rows with kept = [] { kept.append(row) } } " ++
    "entry fn run(rows: Rows): Rows { return copy(rows) }")).toOption
  let fn ← file.fnNamed? "copy"
  Verification.ClaimValue.toResult <$> Verification.claimValue file
    [("argument", .list rows)] (.call fn.name [.path ⟨"argument", ⟨0, 0⟩⟩ []])

#guard evaluateFold [] == some (.list [])
#guard evaluateFold [.parts [("key", .number 7)], .parts [("key", .number 4)]] ==
  some (.list [.parts [("key", .number 7)], .parts [("key", .number 4)]])

end ButtermilkTest.KeyedUniqueness
