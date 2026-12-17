import ButtermilkText
import Buttermilk
import ButtermilkTest.Rules

/-!
# The IR

What lowering gives (notebook: targets/ir): everything explicit, values in
dependency order, and the same run as the source.
-/

namespace ButtermilkTest.IR

open Buttermilk Buttermilk.IR ButtermilkText

/-- The IR of text that reads and checks. -/
def ir (text : String) : Option IR.Program :=
  match parseProgram (withProcess text) with
  | .ok file => if (ruleErrors file).isEmpty then some (lower "points.bm" file) else none
  | .error _ => none

/-- The IR of text as JSON. -/
def irJson (text : String) : String := ((ir text).map (programJson · |>.compress)).getD "none"

def meters := "type Meters: int\nop Meters: +\n"

-- Values come in dependency order.
#guard ((ir (meters ++ "let total: Meters = a + b\nlet a: Meters = 1\nlet b: Meters = 2")).map
  (·.values.map (·.name))) == some ["a", "b", "total"]

-- Names say what they refer to, and `+` says whose operation it is.
#guard irJson (meters ++ "let a: Meters = 1\nlet b: Meters = a + 2") ==
  "{\"contracts\":[],\"files\":[],\"functions\":[],\"operations\":[{\"at\":{\"column\":12,\"line\":2},\"file\":\"\",\"op\":\"+\",\"primitive\":true,\"type\":\"Meters\"}]," ++
  "\"source\":\"points.bm\",\"tests\":[],\"types\":[{\"at\":{\"column\":6,\"line\":1},\"builtin\":false,\"file\":\"\",\"name\":\"Meters\",\"stored\":\"int\"}," ++
  "{\"at\":null,\"builtin\":true,\"file\":\"\",\"name\":\"Count\",\"stored\":\"int\"}]," ++
  "\"values\":[{\"at\":{\"column\":5,\"line\":3},\"file\":\"\",\"name\":\"a\",\"type\":\"Meters\",\"value\":{\"number\":1,\"type\":\"Meters\"}}," ++
  "{\"at\":{\"column\":5,\"line\":4},\"file\":\"\",\"name\":\"b\",\"type\":\"Meters\",\"value\":{\"call\":\"+\",\"kind\":\"primitive\"," ++
  "\"left\":{\"kind\":\"value\",\"ref\":\"a\",\"type\":\"Meters\"},\"right\":{\"number\":2,\"type\":\"Meters\"},\"type\":\"Meters\"}}]," ++
  "\"version\":\"0.0.0\"}"

-- A name alone that is a tag becomes a tag; a local hides a top-level value.
#guard (irJson "type Light: on | off\nlet l: Light = on").contains "\"tag\":\"on\""
#guard (irJson (meters ++ "let a: Meters = 1\nentry fn main(): ExitCode needs { Console } {\n" ++
  "  let a: Meters = 2\n  Console.print(a)\n  return 0\n}" ++ "\nplatform Console {\n  fn print(value: any): unit\n}")).contains
  "\"arguments\":[{\"kind\":\"local\",\"ref\":\"a\",\"type\":\"Meters\"}]"
-- Parameters, and a defined operation.
#guard (irJson (meters ++ "type Point: (x: Meters, y: Meters)\nop Point: + (p, q) = (x = p.x + q.x, y = q.y)")).contains
  "\"of\":{\"kind\":\"param\",\"ref\":\"p\",\"type\":\"Point\"}"
-- Contracts are declared, with their operations and each one's parameters.
#guard (irJson ("type M: int\nlet a: M = 1\nentry fn main(): ExitCode needs { Console } {\n  Console.print(a)\n  return 0\n}" ++
  "\nplatform Console {\n  fn print(value: any): unit\n}")).contains
  ("\"contracts\":[{\"file\":\"\",\"name\":\"Console\",\"operations\":[{\"name\":\"print\"," ++
    "\"params\":[{\"name\":\"value\",\"type\":\"any\"}],\"returns\":\"unit\"}]}]")

-- Running the IR's tests records each call, and what the entry point returns.
def program := meters ++ "type Point: (x: Meters, y: Meters)\nop Point: + (p, q) = (x = p.x + q.x, y = p.y + q.y)\n" ++
  "let o: Point = (x = 1, y = 2) + (x = 3, y = 4)\n" ++
  "entry fn main(): ExitCode needs { Console } {\n  let s: Meters = o.x + o.y\n  Console.print(o)\n  Console.print(s)\n  return 5\n}" ++
  "\nplatform Console {\n  fn print(value: any): unit\n}"
  ++ "\ntest runs {\n  main()\n}"
#guard ((ir program).map fun p => IR.runTestsIR p) ==
  some [("runs", some ["test runs", "  main()", "  Console.print((x = 4, y = 6))", "  Console.print(10)", "  returns 5"])]

-- `buttermilk ir` refuses a file with errors.
#guard (irCommand "points.bm" "type Meters: int\nlet a: Meters = 2147483648").exit == 1

end ButtermilkTest.IR
