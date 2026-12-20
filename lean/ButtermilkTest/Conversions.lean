import ButtermilkText
import Buttermilk

/-! Unwrapping and conversions (notebook: reference/conversions), from the reader
through checking, the conversion proof (K8), evaluation and the IR. -/

namespace ButtermilkTest.Conversions

open Buttermilk ButtermilkText

def errors (s : String) : List Error :=
  match parseProgram s with
  | .ok f => checkAll f
  | .error e => [e]

def ids (s : String) := (errors s).map (·.id.code)

def types :=
  "type Minute: int in 0..<60\ntype SlotLength: int in 10..<61\ntype PushesPerHour: four | six\n\n" ++
  "fn slotLength(pushesPerHour: PushesPerHour): SlotLength {\n  return match pushesPerHour {\n" ++
  "    four => 15\n    six => 10\n  }\n}\n\n"

def slot (clauses : String := "  unwraps Minute, SlotLength\n  ensures result <= minute\n") :=
  types ++
  "fn slotStart(pushesPerHour: PushesPerHour, minute: Minute): Minute\n" ++ clauses ++
  "{\n  let length: SlotLength = slotLength(pushesPerHour)\n  return Minute(minute / length * length)\n}\n\n" ++
  "entry fn run(pushesPerHour: PushesPerHour, minute: Minute): Minute {\n" ++
  "  return slotStart(pushesPerHour, minute)\n}\n\n" ++
  "test quarter {\n  run(four, 37)\n}\n\ntest tenth {\n  run(six, 59)\n}\n"

/-- One function of a minute, `fn next(minute: Minute): Minute`, called with 5. -/
def next (clauses body : String) :=
  "type Minute: int in 0..<60\n\nfn next(minute: Minute): Minute\n" ++ clauses ++
  "{\n  return " ++ body ++ "\n}\n\nentry fn run(): Minute {\n  return next(5)\n}\n"

-- The notebook's `slotStart`: the formula is the body, and both conversions are proved.
#guard ids (slot) == []
#guard ids (slot "  unwraps Minute, SlotLength\n") == []
-- Its guarantee is proved by every input: moving the formula breaks it.
#guard ids ((slot).replace "minute / length * length" "minute / length * length + 1") == ["K5"]

-- `unwraps` is a keyword, and comes before `requires` and `ensures`.
#guard ids "type Minute: int\nlet unwraps: Minute = 1\n" == ["P11"]
#guard ids (slot "  ensures result <= minute\n  unwraps Minute, SlotLength\n") == ["P39"]

-- Only a type's name and one value read as a conversion. With no value, or a part's
-- name then `=`, it reads as before, a call or a tag with parts the checker refuses.
#guard match parseProgram "type Minute: int\nentry fn run(): Minute {\n  return Minute(1)\n}\n" with
  | .ok f => f.fns.any fun g => match g.returnValue with | .convert .. => true | _ => false
  | .error _ => false
#guard ids "type Minute: int\nentry fn run(): Minute {\n  return Minute()\n}\n" == ["F5"]
#guard ids "type Minute: int\nlet m: Minute = Minute(x = 1)\nentry fn run(): Minute {\n  return m\n}\n" == ["V5"]

-- W1: only declared types stored as `int` or `long`, each once.
#guard ids (slot "  unwraps Minute, SlotLength, PushesPerHour\n") == ["W1"]
#guard ids (slot "  unwraps Minute, SlotLength, Minute\n") == ["W1"]
#guard ids (slot "  unwraps Minute, SlotLength, Hour\n") == ["W1"]

-- W2: a conversion names a type its function unwraps.
#guard ids (slot "  unwraps SlotLength\n") == ["W2", "W3"]

-- W3: inside a conversion, only listed types, of the conversion's primitive.
#guard ids (slot "  unwraps Minute\n") == ["W3", "W3"]
#guard ids ("type Count: int\ntype Big: long\n\n" ++
  "fn mix(count: Count, big: Big): Count\n  unwraps Count, Big\n{\n  return Count(count + big)\n}\n\n" ++
  "entry fn run(count: Count, big: Big): Count {\n  return mix(count, big)\n}\n") == ["W3"]

-- W4: text, tags and records stay outside a conversion.
#guard ids (next "  unwraps Minute\n" "Minute(minute + \"one\")") == ["W4"]

-- W5: a conversion belongs in a function body.
#guard ids "type Minute: int\nlet m: Minute = Minute(1)\nentry fn run(): Minute {\n  return m\n}\n" == ["W5"]

-- U15: every type `unwraps` names is used.
#guard ids (("type Hour: int\n" ++ slot "  unwraps Minute, SlotLength, Hour\n").replace
  "entry fn run(" "entry fn hour(hour: Hour): Hour {\n  return hour\n}\n\nentry fn run(") == ["U15"]

-- K8: a conversion into a type with a range is proved for every admitted input.
#guard ids (next "  unwraps Minute\n" "Minute(minute + 1)") == ["K8"]
#guard ids (next "  unwraps Minute\n  requires minute < 59\n" "Minute(minute + 1)") == []
#guard ids ((slot "  unwraps Minute, SlotLength\n").replace "minute / length * length" "minute + length") == ["K8"]
-- An input of no finite set of values cannot prove a conversion into a range yet.
#guard ids ("type Count: int\ntype Minute: int in 0..<60\n\n" ++
  "fn clamp(count: Count): Minute\n  unwraps Minute, Count\n{\n  return Minute(count)\n}\n\n" ++
  "entry fn run(count: Count): Minute {\n  return clamp(count)\n}\n") == ["K8"]
-- A conversion into a type without a range has nothing to prove.
#guard ids ("type Count: int\ntype Minute: int in 0..<60\n\n" ++
  "fn total(count: Count, minute: Minute): Count\n  unwraps Minute, Count\n{\n" ++
  "  return Count(count * 60 + minute)\n}\n\n" ++
  "entry fn run(count: Count, minute: Minute): Count {\n  return total(count, minute)\n}\n") == []

-- A conversion runs as the primitive's arithmetic, and the IR test agrees.
#guard match parseProgram (slot) with
  | .ok file =>
    let results := IR.runTestsIR (IR.lowerSource "slots.bm" file)
    (results.map fun (_, trace) => trace.bind List.getLast?) == [some "  returns 30", some "  returns 50"]
  | .error _ => false

-- The IR marks the conversion; the names inside it keep their own types.
#guard ((irCommand "slots.bm" (slot)).stdout.splitOn "\"convert\"").length == 2

-- `buttermilk fmt` keeps the layout the notebook shows.
#guard match format (slot) with
  | .ok text => text == slot
  | .error _ => false

end ButtermilkTest.Conversions
