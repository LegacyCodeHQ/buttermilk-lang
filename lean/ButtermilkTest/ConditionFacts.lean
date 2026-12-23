import ButtermilkText.Command

/-!
# What a branch learns from its condition

`and`, `or`, `==` and `!=` tell the verifier what holds inside each branch, and
nothing more (notebook: reference/verification#bounds-inside-a-conditional). Each
refusal here is code that could break a requirement.
-/

namespace ButtermilkTest.ConditionFacts

open Buttermilk ButtermilkText

private def verdict (text : String) : List ErrorId :=
  match parseProgram text with
  | .ok file => if (check file).isEmpty then (verify file).map (·.id) else [.P1]
  | .error _ => [.P1]

/-- A call of `use`, which needs `requirement`, in one branch of an `if`. -/
private def program (requirement condition yes no : String) : String :=
  "type N: int\nop N: <, <=, >, >=, ==, !=\ntype P: (x: N, y: N)\n" ++
  "fn use(n: N): N\n  requires " ++ requirement ++ "\n{ return n }\n" ++
  "fn all(a: N, b: N, c: N, p: P): N { return if a < b { 1 } else if a <= b { 1 } else if a > b { 1 } else if a >= b { 1 }" ++
  " else if a == b { 1 } else if a != b { c } else if p.x < p.y { 1 } else { 1 } }\n" ++
  "entry fn run(a: N, b: N, c: N, p: P): N {\n  let seen: N = all(a, b, c, p)\n  return if " ++ condition ++ " { " ++ yes ++ " } else { " ++ no ++ " }\n}\n"

private def yes (requirement condition argument : String) : List ErrorId :=
  verdict (program requirement condition s!"use({argument})" "seen")

private def no (requirement condition argument : String) : List ErrorId :=
  verdict (program requirement condition "seen" s!"use({argument})")

-- After `and` holds, both sides hold, in any order and at any depth.
#guard yes "n > 0" "0 < a and a < 9" "a" == []
#guard yes "n < 9" "0 < a and a < 9" "a" == []
#guard yes "n > 0" "a < 9 and 0 < a and b < c" "a" == []
#guard yes "n > 0" "b < c and (a < 9 and 0 < a)" "a" == []
#guard yes "n > 0" "(b < 3 or c < 3) and 0 < a" "a" == []
-- A field stored as `long` starts from its range (reference/verification#ordering-guards-on-record-fields).
#guard verdict ((program "n > 0" "0 < p.x and p.x < 9" "use(p.x)" "seen").replace "type N: int" "type N: long") == []
#guard verdict ((program "n > 0" "0 <= p.x and p.x < 9" "use(p.x)" "seen").replace "type N: int" "type N: long") == [.K4]
#guard yes "n > 0" "0 <= a and a < 9" "a" == [.K4]
#guard yes "n > 0" "0 < b and a < 9" "a" == [.K4]
#guard yes "n > 0" "0 < p.x and p.y < 9" "p.y" == [.K4]
-- A field stored as `int` has only the ends its comparisons gave, in either order.
#guard yes "n > 0" "0 < p.x" "p.x" == []
#guard yes "n > 0" "p.x > 0" "p.x" == []
#guard no "n > 0" "p.x <= 0" "p.x" == []
#guard yes "n > 0" "0 < p.x and p.x < 9" "p.x" == []
#guard yes "n < 9" "0 < p.x and p.x < 9" "p.x" == []
#guard yes "n > 0" "0 <= p.x and p.x != 0" "p.x" == []
#guard yes "n > 0" "p.x != 0 and 0 <= p.x" "p.x" == []
#guard yes "n > 0" "p.x == 1" "p.x" == []
#guard yes "n == 5" "p.x == 5" "p.x" == []
#guard yes "n == 5" "4 < p.x and p.x < 6" "p.x" == []
#guard yes "n > 0" "0 <= p.x" "p.x" == [.K4]
#guard yes "n > 0" "p.x < 9" "p.x" == [.K4]
#guard yes "n > 0" "0 < p.x" "p.y" == [.K4]
#guard no "n > 0" "0 < p.x" "p.x" == [.K4]
#guard yes "n > 0" "p.x != 0" "p.x" == [.K4]
#guard yes "n > 0" "0 < p.x or 0 < p.y" "p.x" == [.K4]
-- No end is assumed: not even the largest `int`.
#guard yes "n <= 2147483647" "0 < p.x" "p.x" == [.K4]
#guard yes "n >= -2147483648" "p.x < 9" "p.x" == [.K4]

-- After `and` fails, either side may still hold.
#guard no "n > 0" "a <= 0 and b < 9" "a" == [.K4]
#guard no "n > 0" "b < 9 and a <= 0" "a" == [.K4]

-- After `or` fails, both sides fail. After it holds, either may.
#guard no "n > 0" "a <= 0 or 9 <= a" "a" == []
#guard no "n < 9" "a <= 0 or 9 <= a" "a" == []
#guard no "n > 0" "b < c or (9 <= a or a <= 0)" "a" == []
#guard no "n > 0" "(b < c and c < 5) or a <= 0" "a" == []
#guard yes "n > 0" "0 < a or b < 9" "a" == [.K4]
#guard yes "n > 0" "b < 9 or 0 < a" "a" == [.K4]
#guard yes "n > 0" "0 < a and b < 9 or c < 9" "a" == [.K4]
#guard yes "n > 0" "(0 < a or b < 9) and c < 9" "a" == [.K4]
#guard no "n > 0" "(a <= 0 or b < 9) and c < 9" "a" == [.K4]

-- `==` leaves one number, and `!=` leaves one out.
#guard yes "n > 0" "a == 1" "a" == []
#guard yes "n > 0" "1 == a" "a" == []
#guard yes "n > 0" "a == 0" "a" == [.K4]
#guard yes "n == 5" "a == 5" "a" == []
#guard yes "n == 5" "a == 6" "a" == [.K4]
#guard no "n == 5" "a == 5" "a" == [.K4]
#guard no "n == 5" "a != 5" "a" == []
#guard yes "n != 5" "a != 5" "a" == []
#guard yes "n != 5" "5 != a" "a" == []
#guard no "n != 5" "a == 5" "a" == []
#guard no "n != 5" "5 == a" "a" == []
#guard yes "n != 5" "a != 6" "a" == [.K4]
#guard yes "n != 5" "b != 5" "a" == [.K4]
#guard no "n != 5" "a != 5" "a" == [.K4]
#guard yes "n != 5" "a == 5" "a" == [.K4]
#guard yes "n != 5" "a == b" "a" == [.K4]
#guard yes "n != 5" "a != b" "a" == [.K4]
#guard yes "n != 5" "p.x != 5" "p.x" == []
#guard yes "n != 5" "p.x != 5" "p.y" == [.K4]

-- Together, and with a bound that an excluded number moves.
#guard yes "n != 5" "0 < a and a < 9 and a != 5" "a" == []
#guard yes "n != 5" "0 < a and a < 9" "a" == [.K4]
#guard no "n != 5" "a == 4 or a == 5" "a" == []
#guard yes "n != 5" "a != 5 or b < 9" "a" == [.K4]
#guard no "n != 5" "a == 5 and b < 9" "a" == [.K4]
#guard yes "n > 0" "0 <= a and a != 0" "a" == []
#guard yes "n > 0" "a != 0 and 0 <= a" "a" == []
#guard yes "n > 2" "a != 1 and a != 2 and a != 0 and 0 <= a" "a" == []
#guard yes "n > 2" "a != 1 and a != 0 and 0 <= a" "a" == [.K4]
#guard verdict (program "n > 0" "a != 0" "if 0 <= a { use(a) } else { 1 }" "seen") == []

-- The order of two values, from a comparison inside a joined condition.
private def ordered (condition : String) : List ErrorId :=
  verdict ("type N: int\nop N: <, <=, ==, !=\nfn le(a: N, b: N): N\n  requires a <= b\n" ++
    "{ return if a <= 0 { a } else { b } }\nentry fn run(a: N, b: N, c: N): N {\n  return if " ++ condition ++
    " { le(a, b) } else if a < b { 1 } else if a == b { 2 } else if a != c { 3 } else { 4 }\n}\n")
#guard ordered "a < b and c < 5" == []
#guard ordered "a == b" == []
#guard ordered "a < b or c < 5" == [.K4]
#guard ordered "a != b" == [.K4]
#guard ordered "b < a and c < 5" == [.K4]

-- What a name is known not to be follows an alias.
private def local_ (binding argument : String) : List ErrorId :=
  verdict (program "n != 5" "a != 5" s!"\n    let {binding}\n    use({argument})\n  " "seen")
#guard local_ "d: N = a" "d" == []
#guard local_ "d: N = b" "d" == [.K4]
-- It ends with the branch.
#guard verdict ((program "n != 5" "a < b" "1" "seen").replace "  return if a < b"
  "  let d: N = if a != 5 { use(a) } else { 1 }\n  let e: N = use(a)\n  return if d < e") == [.K4]

-- The message names what is left out.
#guard (checkCommand "p.bm" (program "n != 5" "0 < a and a < 9 and a != 4" "use(a)" "seen")).stderr.contains
  "the known range is 1 to 8, except 4"

#guard (checkCommand "p.bm" (program "n > 5" "0 < p.x" "use(p.x)" "seen")).stderr.contains
  "the known lower bound is 1"

-- The requirement can be on a field of the record passed, and the field can be nested.
private def record (condition argument : String) : List ErrorId :=
  verdict ("type N: int\nop N: <, -\ntype T: (hours: N)\ntype U: (task: T)\nfn plan(task: T): N\n  requires task.hours > 0\n" ++
    "{ return task.hours }\nfn less(n: N): N { return n - 1 }\nentry fn run(a: T, b: T, u: U): N {\n  return if " ++ condition ++ " { plan(" ++ argument ++
    ") } else if a.hours < b.hours { less(a.hours) } else { u.task.hours }\n}\n")
#guard record "0 < a.hours" "a" == []
#guard record "0 < a.hours" "b" == [.K4]
#guard record "a.hours < 9" "a" == [.K4]
#guard record "0 < u.task.hours" "u.task" == []
#guard record "0 < u.task.hours" "a" == [.K4]

-- Arithmetic on an `int` field uses the ends that are known, when the result must fit.
private def sum (requirement condition argument : String) : List ErrorId :=
  verdict ("type N: int\nop N: <, +, -\ntype T: (hours: N, spent: N)\nfn plan(n: N): N\n  requires " ++ requirement ++
    "\n{ return n }\nfn less(n: N, m: N): N { return n - m + 1 }\nentry fn run(t: T): N {\n  return if " ++ condition ++
    " { plan(" ++ argument ++ ") } else { less(t.hours, t.spent) }\n}\n")
#guard sum "n > 0" "1 < t.hours and t.hours < 9" "t.hours - 1" == []
#guard sum "n > 0" "0 < t.hours and t.hours < 9" "t.hours - 1" == [.K4]
#guard sum "n < 9" "0 < t.hours and t.hours < 8" "t.hours + 1" == []
#guard sum "n < 9" "0 < t.hours and t.hours < 9" "t.hours + 1" == [.K4]
#guard sum "n > 0" "1 < t.hours" "t.hours - 1" == []
#guard sum "n > 0" "0 < t.hours" "t.hours - 1" == [.K4]
#guard sum "n > 0" "1 < t.hours and t.spent < 9" "t.hours - 1" == []
#guard sum "n > 0" "1 < t.spent and t.hours < 9" "t.hours - 1" == [.K4]
-- Adding may pass the largest `int`, and taking away may pass the smallest.
#guard sum "n > 0" "0 < t.hours" "t.hours + 1" != []
#guard sum "n < 9" "t.hours < 9" "t.hours - 1" != []
#guard sum "n < 9" "t.hours < 8" "t.hours + 1" == []
#guard sum "n < 9" "t.hours < 9" "t.hours + 1" == [.K4]
#guard sum "n > 0" "2 < t.hours" "t.hours - 1 - 1" == []
#guard sum "n > 0" "1 < t.hours" "t.hours - 1 - 1" == [.K4]
#guard sum "n > 0" "1 < t.hours" "t.hours - 1 + 1" != []
#guard sum "n > 0" "0 < t.hours and 0 < t.spent" "t.hours + t.spent" != []
#guard sum "n > 0" "4 < t.hours and t.spent < 4" "t.hours - t.spent" != []
#guard sum "n > 0" "4 < t.hours and 0 < t.spent and t.spent < 4" "t.hours - t.spent" == []
#guard sum "n > 0" "4 < t.hours and t.spent < 9 and 0 < t.spent" "t.hours - t.spent" == [.K4]
-- A `long` wraps, and starts from its own ends.
private def wideSum (requirement condition argument : String) : List ErrorId :=
  verdict ("type N: long\nop N: <, +, -\ntype T: (hours: N)\nplatform Clock {\n  fn now(): N\n}\nfn plan(n: N): N\n  requires " ++
    requirement ++ "\n{ return n }\nfn less(n: N): N { return n - 1 + 1 }\nentry fn run(t: T): N needs { Clock } {\n" ++
    "  let v: N = Clock.now()\n  return if " ++ condition ++ " { plan(" ++ argument ++ ") } else { less(t.hours) }\n}\n")
#guard wideSum "n > 0" "1 < v" "v - 1" == []
#guard wideSum "n > 0" "0 < v" "v - 1" == [.K4]
#guard wideSum "n > 0" "0 < v" "v + 1" != []
#guard wideSum "n > 0" "0 < v and v < 9223372036854775807" "v + 1" == []
#guard wideSum "n < 9" "v < 9" "v - 1" != []
#guard sum "n > 0" "1 < t.hours or t.hours < 9" "t.hours - 1" == [.K4]
#guard sum "n > 0" "4 < t.hours and t.hours < 9 and 0 < t.spent and t.spent < 5" "t.hours - t.spent" == []
#guard sum "n > 0" "4 < t.hours and t.hours < 9 and 0 < t.spent and t.spent < 6" "t.hours - t.spent" == [.K4]
-- The sum itself must still fit.
#guard sum "n > 0" "0 < t.hours and t.hours <= 2147483647" "t.hours + 1" != []
#guard (sum "n > 0" "0 < t.hours and t.hours < 2147483648" "t.hours + 1") != []
#guard sum "n > 0" "0 < t.hours and t.hours < 2147483647" "t.hours + 1" == []

-- The sum keeps its range under a name, and so does the field.
private def named (requirement condition value argument : String) : List ErrorId :=
  verdict ("type N: int\nop N: <, -\ntype T: (hours: N, spent: N)\nfn plan(n: N): N\n  requires " ++ requirement ++
    "\n{ return n }\nfn less(n: N, m: N): N { return n - m }\nentry fn run(t: T): N {\n  return if " ++ condition ++
    " {\n    let rest: N = " ++ value ++ "\n    let last: N = rest - 1\n    less(plan(" ++ argument ++
    "), last)\n  } else { less(t.hours, t.spent) }\n}\n")
#guard named "n > 0" "1 < t.hours and t.hours < 9" "t.hours - 1" "rest" == []
#guard named "n > 0" "2 < t.hours and t.hours < 9" "t.hours - 1" "last" == []
#guard named "n > 0" "1 < t.hours and t.hours < 9" "t.hours - 1" "last" == [.K4]
#guard named "n > 0" "0 < t.hours and t.hours < 9" "t.hours - 1" "rest" == [.K4]
#guard named "n > 0" "1 < t.spent and t.spent < 9" "t.hours - 1" "rest" == [.K4]
#guard named "n > 0" "0 < t.hours and t.hours < 9" "t.hours" "rest" == []

-- A check inside a loop counts for that turn and that name only.
private def loop (body : String) : List ErrorId :=
  verdict ("type N: int\nop N: <, +\ntype Ns: list<N>\ntype T: (h: N, all: Ns)\ntype Ts: list<T>\n" ++
    "fn plan(n: N): N\n  requires n > 0\n{ return n }\nfn use(a: N, b: N): N { return if a < b { a + b } else { a } }\n" ++
    "fn whole(t: T): N { return for m in t.all with inner = 0 { inner + m } }\n" ++
    "entry fn other(t: T): N { return whole(t) }\nentry fn run(ts: Ts, n: N): N {\n  return " ++ body ++ "\n}\n")
#guard loop "for t in ts with sum = 0 { if 0 < t.h { sum + plan(t.h) } else { use(sum, n) } }" == []
#guard loop "for t in ts with sum = 0 { if 0 < t.h { sum + plan(n) } else { use(sum, n) } }" == [.K4]
#guard loop "for t in ts with sum = 0 { if 0 < t.h { plan(sum) } else { use(sum, n) } }" == [.K4]
#guard loop "for t in ts with sum = 0 { if 0 < sum { plan(sum) } else { use(t.h, n) } }" == []
-- What holds where a loop starts says nothing of its item or its total.
#guard loop "if 0 < n { for t in ts with sum = n { use(t.h, plan(n)) + sum } } else { 1 }" == []
#guard loop "if 0 < n { for t in ts with sum = n { use(t.h, plan(sum)) } } else { 1 }" == [.K4]
#guard loop "if 0 < n { for t in ts with sum = n { use(sum, plan(t.h)) } } else { 1 }" == [.K4]
-- A loop inside a loop.
#guard loop "for t in ts with sum = 0 { if 0 < t.h { for m in t.all with inner = sum { use(m, inner) + plan(t.h) } } else { n } }" == []
#guard loop "for t in ts with sum = 0 { if 0 < t.h { for m in t.all with inner = sum { use(t.h, inner) + plan(m) } } else { n } }" == [.K4]
#guard loop "for t in ts with sum = 0 { for m in t.all with inner = sum { if 0 < m { use(t.h, inner) + plan(m) } else { n } } }" == []

-- A joined condition of many comparisons is read in little time.
#guard yes "n > 0" (String.intercalate " and " (List.replicate 60 "a < 9") ++ " and 0 < a") "a" == []

end ButtermilkTest.ConditionFacts
