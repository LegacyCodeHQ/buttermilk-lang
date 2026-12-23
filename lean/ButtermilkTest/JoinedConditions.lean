import ButtermilkText.Command
import ButtermilkText.Format

/-!
# Conditions joined by `and` and `or`

What they mean for each outcome of their comparisons, how they group, what they
refuse, and their layout (notebook: reference/operations#and-and-or). That the side
which decides nothing makes no platform call is the conformance example
`joined_conditions.bm`, which every target runs.
-/

namespace ButtermilkTest.JoinedConditions

open Buttermilk ButtermilkText

private def program (condition : String) : String :=
  "type N: int\nop N: <\n\ntype M: long\nop M: <\n\nentry fn run(a: N, b: N, c: N, m: M): N {\n  return if " ++
  condition ++ " {\n    1\n  } else {\n    m2(a, b, c, m)\n  }\n}\n\nfn m2(a: N, b: N, c: N, m: M): N {\n" ++
  "  return if a < b {\n    2\n  } else if b < c {\n    2\n  } else if m < 0 {\n    2\n  } else {\n    2\n  }\n}\n"

private def outcome (condition : String) (a b c m : Int) : Option Bool := do
  let file ← (parseProgram (program condition)).toOption
  let fn ← file.fns.find? (·.name.text == "run")
  match evalSourceValue file true 64
    [("a", .number a), ("b", .number b), ("c", .number c), ("m", .number m)] fn.returnValue fn.result.text with
  | some (.number 1) => some true
  | some (.number 2) => some false
  | _ => none

private def bits : List Int := [0, 1]

/-- A condition whose comparisons hold when `a`, `b` and `c` are 1, and what it
means, agree on every outcome. -/
private def means (condition : String) (meaning : Bool → Bool → Bool → Bool) : Bool :=
  bits.all fun a => bits.all fun b => bits.all fun c =>
    outcome condition a b c 0 == some (meaning (a == 1) (b == 1) (c == 1))

#guard means "0 < a and 0 < b" fun a b _ => a && b
#guard means "0 < a or 0 < b" fun a b _ => a || b
#guard means "0 < a and 0 < b and 0 < c" fun a b c => a && b && c
#guard means "0 < a or 0 < b or 0 < c" fun a b c => a || b || c
-- `and` binds tighter, on either side.
#guard means "0 < a or 0 < b and 0 < c" fun a b c => a || (b && c)
#guard means "0 < a and 0 < b or 0 < c" fun a b c => (a && b) || c
#guard means "0 < a and 0 < b or 0 < c and 0 < a" fun a b c => (a && b) || (c && a)
#guard means "0 < a or 0 < b and 0 < c or 0 < b" fun a b c => a || (b && c) || b

-- Parentheses group it another way, at either side, inside one another and around it all.
#guard means "(0 < a or 0 < b) and 0 < c" fun a b c => (a || b) && c
#guard means "0 < a and (0 < b or 0 < c)" fun a b c => a && (b || c)
#guard means "(0 < a or 0 < b) and (0 < b or 0 < c)" fun a b c => (a || b) && (b || c)
#guard means "0 < c and (0 < a and (0 < b or 0 < c) or 0 < b)" fun a b c => c && ((a && (b || c)) || b)
#guard means "((0 < a or 0 < b) and 0 < c or 0 < a) and 0 < b" fun a b c => (((a || b) && c) || a) && b
#guard means "(0 < a or 0 < b)" fun a b _ => a || b
#guard means "0 < a or (0 < b and 0 < c)" fun a b c => a || (b && c)

private def errors (condition : String) : List ErrorId :=
  match parseProgram (program condition) with
  | .ok file => (check file).map (·.id)
  | .error e => [e.id]

-- Each comparison keeps its own type and its own rules.
#guard errors "0 < a and m < 5" == []
#guard (errors "0 < a and m < b").contains .O9
#guard errors "0 < a and m < 5 or b <= c" == [.O4]
#guard errors "0 < a or 1 < 2" == [.IF1]
#guard (errors "zero < a and 0 < b") == (errors "zero < a")
-- A wrong branch is reported once, though the condition has two comparisons.
#guard (match parseProgram ((program "0 < a and 0 < b").replace "    1\n" "    99999999999\n") with
  | .ok file => (check file).map (·.id) == [.V5]
  | .error _ => false)
-- What does not read.
#guard errors "0 < a and" == [.P6]
#guard errors "and 0 < a" == [.P6]
#guard errors "0 < a and b" == [.P34]
#guard errors "a and 0 < b" == [.P34]
#guard errors "(0 < a or 0 < b) and 0 < c" == []
-- Parentheses that group nothing, are not closed, or hold a comparison as a value.
#guard errors "(0 < a) and 0 < b" == [.P40]
#guard errors "(0 < a)" == [.P40]
#guard errors "((0 < a or 0 < b)) and 0 < c" == [.P40]
#guard errors "(0 < a or 0 < b) < c" == [.P40]
#guard (errors "(0 < a or 0 < b and 0 < c") != []
#guard errors "(0 < a or (b)) and 0 < c" == [.P34]
#guard errors "() and 0 < c" != []
-- A comparison inside them keeps its own rules.
#guard (errors "(0 < a or m < b) and 0 < c").contains .O9
-- Deep nesting reads, and in little time.
#guard errors (String.join (List.replicate 60 "(") ++ "0 < a or 0 < b" ++ String.join (List.replicate 60 " and 0 < c or 0 < a)")) == []

-- The layout keeps a condition on one line, and the text comes back whole.
#guard ["(0 < a or 0 < b) and 0 < c", "0 < a and (b < c or (a < b or m < 5) and 0 < c)", "(0 < a or 0 < b)", "0 < a and 0 < b", "0 < a or b < c and m < 5 or 0 < c", "a < b and 0 < c"].all fun condition =>
  format (program condition) |>.toOption |>.any (· == program condition)
#guard (format (program "0<a   and\n b<c or(a) < b")).isOk == false
#guard (format (program "0<a   and\n b<c or a< b")).toOption == some (program "0 < a and b < c or a < b")
#guard ((readCst (program "0 < a and b < c or a < b")).toOption.map (·.write)) == some (program "0 < a and b < c or a < b")
#guard ((readCst (program "(0 < a or 0 < b) and (a < b or 0 < c)")).toOption.map (·.write)) ==
  some (program "(0 < a or 0 < b) and (a < b or 0 < c)")
#guard (format (program "( 0<a or\n0 < b )and( a<b or 0<c)")).toOption ==
  some (program "(0 < a or 0 < b) and (a < b or 0 < c)")

-- The verifier takes both branches of a joined condition as possible: it never
-- trusts a bound the condition would give, and still checks what each branch does.
private def bounded (condition value : String) : List ErrorId :=
  match parseProgram ("type N: int\nop N: <\nfn positive(n: N): N requires n > 0 { return n }\n" ++
    "entry fn run(a: N, b: N): N { return if " ++ condition ++ " { positive(" ++ value ++ ") } else { b } }\n") with
  | .ok file => if (check file).isEmpty then (verify file).map (·.id) else []
  | .error _ => []

#guard bounded "0 < a and a < b" "1" == []
#guard bounded "0 < a and a < b" "0" == [.K4]
#guard bounded "0 < a or a < b" "a" == [.K4]
#guard bounded "0 < a and a < b" "a" == [.K4]

end ButtermilkTest.JoinedConditions
