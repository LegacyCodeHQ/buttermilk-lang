import ButtermilkText.Command

/-!
# What the verifier remembers, and where

Every kind of value is paired with every way of checking and using it. A pair is a
safe program, and one that differs only in a check too weak for the use. The table
at the end says which safe programs are accepted. It must match exactly, so a new
gap and a closed one both show. The weaker program must be refused in every pair,
which no table can waive.

A new way to bind a name belongs in `values`, and a new way to check or use one in
`uses`. These are tests of examples, not proofs.
-/

namespace ButtermilkTest.ProverCoverage

open Buttermilk ButtermilkText

/-- A value to check, and the program around the code that checks it. -/
private structure Kind where
  name : String
  /-- How the checked value is written. -/
  value : String
  before : String := "  return "
  after : String := ""
  storage : String := "int"

private def values : List Kind := [
  { name := "input", value := "n" },
  { name := "int field", value := "t.h" },
  { name := "long field", value := "t.h", storage := "long" },
  { name := "nested field", value := "u.t.h" },
  { name := "let name", value := "v", before := "  let v: N = n\n  return " },
  { name := "let of a field", value := "v", before := "  let v: N = t.h\n  return " },
  { name := "field of a let", value := "v.h", before := "  let v: T = t\n  return " },
  { name := "function result", value := "v", before := "  let v: N = same(n)\n  return " },
  { name := "platform reply", value := "v", before := "  let v: N = Clock.now()\n  return " },
  { name := "field of a reply", value := "v.h", before := "  let v: T = Clock.read()\n  return " },
  { name := "loop item", value := "x", before := "  return for x in ns with sum = 0 {\n", after := "\n  }" },
  { name := "field of an item", value := "x.h", before := "  return for x in ts with sum = 0 {\n", after := "\n  }" },
  { name := "loop total", value := "sum", before := "  return for x in ns with sum = 0 {\n", after := "\n  }" },
  { name := "let in a loop", value := "v", before := "  return for x in ns with sum = 0 {\n let v: N = x\n", after := "\n  }" }]

/-- A check and a use of the value, `V`. `K` is the check: `safe` in the program to
accept, and `weak` in the one to refuse. -/
private structure Use where
  name : String
  code : String
  safe : String
  weak : String

private def uses : List Use := [
  { name := "argument", code := "if K { above(V) } else { 1 }", safe := "0 < V", weak := "0 <= V" },
  { name := "else", code := "if K { 1 } else { above(V) }", safe := "V <= 0", weak := "V < 0" },
  { name := "and", code := "if K { above(V) } else { 1 }", safe := "w < 5 and 0 < V", weak := "w < 5 or 0 < V" },
  { name := "or, else", code := "if K { 1 } else { above(V) }", safe := "w < 5 or V <= 0", weak := "w < 5 and V <= 0" },
  { name := "==", code := "if K { above(V) } else { 1 }", safe := "V == 1", weak := "V == 0" },
  { name := "!=", code := "if K { not5(V) } else { 1 }", safe := "V != 5", weak := "V != 6" },
  { name := "nested if", code := "if K { if w < 5 { above(V) } else { 1 } } else { 1 }", safe := "0 < V", weak := "0 <= V" },
  { name := "in a match", code := "if K { match s {\n a => above(V)\n b => 1\n} } else { 1 }", safe := "0 < V", weak := "0 <= V" },
  { name := "in a loop", code := "if K { for y in ns with all = 0 { all + y + above(V) } } else { 1 }", safe := "0 < V", weak := "0 <= V" },
  { name := "renamed", code := "if K {\n let r: N = V\n above(r)\n} else { 1 }", safe := "0 < V", weak := "0 <= V" },
  { name := "sum, two ends", code := "if K { above(V - 1) } else { 1 }", safe := "1 < V and V < 9", weak := "0 < V and V < 9" },
  { name := "sum, one end", code := "if K { above(V - 1) } else { 1 }", safe := "1 < V", weak := "0 < V" },
  { name := "named sum", code := "if K {\n let r: N = V - 1\n above(r)\n} else { 1 }", safe := "1 < V and V < 9", weak := "0 < V and V < 9" },
  { name := "two values", code := "if K { ordered(w, V) } else { 1 }", safe := "w <= V", weak := "V <= w" },
  { name := "result of if", code := "above(if K { V } else { 1 })", safe := "0 < V", weak := "0 <= V" },
  { name := "named sum, one end", code := "if K {\n let r: N = V - 1\n above(r)\n} else { 1 }", safe := "1 < V", weak := "0 < V" },
  { name := "let in an if", code := "above(if K {\n let r: N = V\n r\n} else { 1 })", safe := "0 < V", weak := "0 <= V" }]

private def program (kind : Kind) (use : Use) (check : String) : String :=
  "type N: " ++ kind.storage ++ "\nop N: <, <=, ==, !=, +, -\ntype S: a | b\ntype Ns: list<N>\ntype T: (h: N)\n" ++
  "type Ts: list<T>\ntype U: (t: T)\nplatform Clock {\n  fn now(): N\n  fn read(): T\n}\n" ++
  "fn above(n: N): N\n  requires n > 0\n{ return n }\nfn not5(n: N): N\n  requires n != 5\n{ return n }\n" ++
  "fn ordered(a: N, b: N): N\n  requires a <= b\n{ return if a <= 0 { a } else { b } }\nfn same(n: N): N { return n }\n" ++
  "entry fn run(n: N, w: N, s: S, t: T, u: U, ns: Ns, ts: Ts): N " ++ (if (kind.before.splitOn "Clock").length > 1 then "needs { Clock } " else "") ++ "{\n" ++ kind.before ++
  ((use.code.replace "K" check).replace "V" kind.value) ++ kind.after ++ "\n}\n"

private inductive Answer where
  | accepted | refused | broken (why : String)
  deriving BEq

/-- What the program does not use is beside the point, and anything else wrong with it
is a mistake in this file. -/
private def answer (text : String) : Answer :=
  match parseProgram text with
  | .error e => .broken e.id.code
  | .ok file =>
    match (check file).filter (fun e => !e.id.code.startsWith "U") with
    | e :: _ => .broken e.id.code
    | [] =>
      match verify file with
      | [] => .accepted
      | errors => if errors.all (·.id == .K4) then .refused else .broken (String.intercalate " " (errors.map (·.id.code)))

private def cell (kind : Kind) (use : Use) : String :=
  match answer (program kind use use.safe), answer (program kind use use.weak) with
  | .accepted, .refused => "yes"
  | .refused, .refused => "gap"
  | .broken why, _ | _, .broken why => why
  | _, .accepted => "UNSAFE"

/-- One row for each value and one column for each use, numbered in order. -/
private def table : String :=
  let pad := fun (width : Nat) (text : String) => text ++ String.ofList (List.replicate (width - text.length) ' ')
  let line := fun (first : String) (rest : List String) =>
    (pad 18 first ++ String.join (rest.map (pad 5))).trimAsciiEnd.toString
  String.intercalate "\n" (
    (uses.zipIdx.map fun (use, i) => s!"{i + 1}. {use.name}") ++
    [line "" (uses.zipIdx.map fun (_, i) => toString (i + 1))] ++
    values.map fun kind => line kind.name (uses.map (cell kind)))

-- To record a change, copy what this prints.
/--
info: 1. argument
2. else
3. and
4. or, else
5. ==
6. !=
7. nested if
8. in a match
9. in a loop
10. renamed
11. sum, two ends
12. sum, one end
13. named sum
14. two values
15. result of if
16. named sum, one end
17. let in an if
                  1    2    3    4    5    6    7    8    9    10   11   12   13   14   15   16   17
input             yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes
int field         yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  gap
long field        yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  gap
nested field      yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  gap
let name          yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes
let of a field    yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  gap
field of a let    yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  gap
function result   yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  gap
platform reply    yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  gap
field of a reply  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  gap
loop item         yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  gap
field of an item  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  gap
loop total        yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  gap
let in a loop     yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  yes  gap
-/
#guard_msgs in
#eval IO.println table

#guard (table.splitOn "UNSAFE").length == 1

-- The same holds where every number is a `long`.
#guard (values.map ({ · with storage := "long" })).all fun kind =>
  uses.all fun use => cell kind use ==
    cell (values.find? (·.name == kind.name) |>.getD kind) use

end ButtermilkTest.ProverCoverage
