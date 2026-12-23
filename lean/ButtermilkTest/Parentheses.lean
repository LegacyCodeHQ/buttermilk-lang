import ButtermilkText.Command
import ButtermilkText.Format

/-!
# Parentheses around an operation

What they group, what they refuse, their layout, and what the grouped operations
give (notebook: reference/operations#parentheses).
-/

namespace ButtermilkTest.Parentheses

open Buttermilk ButtermilkText

/-- `value` as what an entry point of three numbers returns. -/
private def program (value : String) : String :=
  "type N: int\nop N: +, -, *, /\n\nfn all(a: N): N {\n  return a + a - a * a / a\n}\n\n" ++
  "entry fn run(a: N, b: N, c: N): N {\n  return " ++ value ++ "\n}\n\n" ++
  "entry fn use(a: N): N {\n  return all(a)\n}\n\ntest t {\n  run(20, 7, 2)\n}\n"

/-- What `value` gives for a = 20, b = 7, c = 2. -/
private def gives (value : String) : Option String :=
  match parseProgram (program value) with
  | .ok file => (IR.runTestsIR (IR.lowerSource "p.bm" file)).head?.bind fun (_, trace) => trace.bind List.getLast?
  | .error _ => none

/-- The reading error `value` gives, and its column in the value. -/
private def refused (value : String) : Option (ErrorId × Nat) :=
  match parse (program value) with
  | .ok _ => none
  | .error e => some (e.id, e.position.column - 9)

private def accepted (value : String) : Bool := (checkCommand "p.bm" (program value)).exit == 0

private def keepsLayout (value : String) : Bool :=
  match format (program value) with
  | .ok text => text == program value
  | .error _ => false

/-- Values, and what each gives. Every one but the last two gives something else
without its parentheses. -/
private def cases : List (String × String) :=
  [("(a + b) / c", "13"), ("a - (b - c)", "15"), ("a / (b / c)", "6"), ("a / (b * c)", "1"),
   ("a - (b + c)", "11"), ("(a + b) * (b - c)", "135"), ("((a + b) / c + 1) * c", "28"),
   ("(-1 - a) * (b - c)", "-105"), ("all((a + b) / c)", "13"), ("a * (b - (c - 1))", "120"),
   ("a + (b * c)", "34"), ("(a + b) - c", "25")]

#guard cases.all fun (value, result) =>
  accepted value && gives value == some s!"  returns {result}" && keepsLayout value

-- Parentheses that group nothing.
#guard refused "(a)" == some (.P40, 1)
#guard refused "(5)" == some (.P40, 1)
#guard refused "(-5)" == some (.P40, 1)
#guard refused "(all(a))" == some (.P40, 1)
#guard refused "((a + b))" == some (.P40, 1)
#guard refused "a + (b)" == some (.P40, 5)
#guard refused "(0..<a)" == some (.P40, 1)
-- Not closed, or followed by something else.
#guard (refused "(a + b").map (·.1) == some .P40
#guard refused "(a + b, c)" == some (.P40, 7)
#guard refused "(a + )" == some (.P6, 6)
#guard refused "-(a + b)" == some (.P6, 2)
-- A value's parts read as before, and give the errors they gave.
#guard refused "(x = 0, y = 0)" == none
#guard refused "()" == some (.P7, 2)
#guard refused "(x 0)" == some (.P8, 4)

-- Extra whitespace is laid out away, and formatting twice changes nothing more.
#guard (match format (program "( a+b )/c") with
  | .ok text => text == program "(a + b) / c"
  | .error _ => false)

-- Inside parts, lists, conditions, conversions, op bodies and guarantees.
#guard (checkCommand "p.bm" <|
  "type N: int\nop N: +, -, /, <\ntype P: (x: N)\nop P: + (p, q) = (x = (p.x + q.x) / 2)\n" ++
  "type Ns: list<N>\ntype M: int\n" ++
  "fn half(a: N, m: M): M\n  unwraps N, M\n{\n  return M((a + m) / 2)\n}\n" ++
  "entry fn list(a: N): Ns { return [(a + 1) / 2, a - (a - 1)] }\n" ++
  "entry fn pick(a: N, b: N): N { return if (a + b) / 2 < b { a } else { (a + b) / 2 } }\n" ++
  "entry fn mid(p: P, q: P): P { return p + q }\n" ++
  "entry fn convert(a: N, m: M): M { return half(a, m) }\n").stderr == ""

-- A block's last value that starts with `(` after a step ending in a name reads as
-- a call, and is refused; after a step ending otherwise it is the block's value.
#guard refused "if a < b { let d: N = b\n(d + a) / c } else { a }" != none
#guard accepted "if a < b {\n    let d: N = b + 1\n    (d + a) / c\n  } else {\n    a\n  }" == false
#guard refused "if a < b { let d: N = b + 1\n(d + a) / c } else { a }" == none

end ButtermilkTest.Parentheses
