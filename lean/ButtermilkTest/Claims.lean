import ButtermilkText.Command
import ButtermilkTest.Format

/-! Guarantees written as expressions, proved by running the function on every input
(notebook: reference/verification, Contracts as expressions). -/

namespace ButtermilkTest.Claims

open Buttermilk ButtermilkText
open ButtermilkTest.Format (formatsAs)

/-- The first line the checker writes, or `ok`. -/
def firstLine (name text : String) : String :=
  let out := checkCommand name text
  if out.exit == 0 then "ok" else (out.stderr.splitOn "\n").headD ""

def slots (sixAt : String := "50") (claim : String :=
    "ensures result == minute / slotLength(pushesPerHour) * slotLength(pushesPerHour)") : String :=
  "type Minute: int in 0..<60\nop Minute: <=\ntype PushesPerHour: four | six\n" ++
  "fn slotLength(pushesPerHour: PushesPerHour): Minute { return match pushesPerHour { four => 15 six => 10 } }\n" ++
  "fn slotStart(pushesPerHour: PushesPerHour, minute: Minute): Minute\n  ensures result <= minute\n  " ++ claim ++ "\n" ++
  "{ return match pushesPerHour {\n" ++
  "four => if 45 <= minute { 45 } else if 30 <= minute { 30 } else if 15 <= minute { 15 } else { 0 }\n" ++
  "six => if " ++ sixAt ++ " <= minute { 50 } else if 40 <= minute { 40 } else if 30 <= minute { 30 } " ++
  "else if 20 <= minute { 20 } else if 10 <= minute { 10 } else { 0 } } }\n" ++
  "entry fn run(pushesPerHour: PushesPerHour, minute: Minute): Minute { return slotStart(pushesPerHour, minute) }\n"

-- The full slot rule is proved by running all 120 inputs.
#guard firstLine "slots.bm" (slots) == "ok"
-- A boundary one minute late is reported with the input that breaks it.
#guard firstLine "slots.bm" (slots "51") ==
  "error[K5]: counterexample to the guarantee of `slotStart`: for pushesPerHour = six, minute = 50 the result is 40"
-- A false claim fails at the first input that breaks it.
#guard (firstLine "slots.bm" (slots "50" "ensures result + slotLength(pushesPerHour) == minute")).startsWith
  "error[K5]: counterexample to the guarantee of `slotStart`: for pushesPerHour = four, minute = 0"

-- The reader keeps the clause forms, and reads the rest as expressions.
#guard match parseProgram (slots) with
  | .ok f => f.fns.any fun g => g.name.text == "slotStart" && g.post.length == 1 && g.claims.length == 1
  | .error _ => false
-- A name on the right that is no parameter is a tag, not the input.
#guard match parseProgram
    "type D: go | stop\nfn f(d: D): D\n  ensures result != stop\n{ return d }\n" with
  | .ok f => f.fns.any fun g => g.post.isEmpty && g.claims.length == 1
  | .error _ => false

-- Values of a type with choices compare as equal or not.
def decisions (retry : String) : String :=
  "type Attempt: firstTry | retry\ntype Decision: sync | retrySync | wait\n" ++
  "fn next(attempt: Attempt, other: Decision): Decision\n  ensures result != retrySync\n" ++
  "{ return match attempt { firstTry => sync retry => " ++ retry ++ " } }\n" ++
  "entry fn run(attempt: Attempt, other: Decision): Decision { return next(attempt, other) }\n"

#guard firstLine "decisions.bm" (decisions "other") ==
  "error[K5]: counterexample to the guarantee of `next`: for attempt = retry, other = retrySync the result is retrySync"

-- A requirement narrows the inputs the function runs on.
def half (bound : String) : String :=
  "type Minute: int in 0..<60\nfn half(minute: Minute): Minute\n  requires minute >= " ++ bound ++
  "\n  ensures result * 2 >= 60\n{ return minute }\nentry fn run(): Minute { return half(45) }\n"

#guard firstLine "half.bm" (half "30") == "ok"
#guard firstLine "half.bm" (half "29") ==
  "error[K5]: counterexample to the guarantee of `half`: for minute = 29 the result is 29"

-- A parameter with no finite set of values is reported, not assumed.
#guard firstLine "same.bm"
  "type Count: long\nfn same(count: Count): Count\n  ensures result * 1 == count\n{ return count }\nentry fn run(count: Count): Count { return same(count) }\n" ==
  "error[K5]: cannot prove this guarantee of `same`: a parameter takes too many values to run the function on each; give it a type with a range or with choices"

-- Dividing by zero prevents evaluation of the comparison.
#guard firstLine "id.bm"
  "type Minute: int in 0..<60\nfn id(minute: Minute): Minute\n  ensures result / minute == 1\n{ return minute }\nentry fn run(): Minute { return id(5) }\n" ==
  "error[K5]: cannot prove this guarantee of `id`: for minute = 0 the result is 0, but the comparison or guard could not be evaluated"

-- A function a claim calls is used.
#guard firstLine "slots.bm" (slots) == "ok"

-- The formatter keeps a claim on its line.
#guard formatsAs
  "fn f(m: M): M\n  ensures result==m/length(m)*length(m)\n{\n  return m\n}\n"
  "fn f(m: M): M\n  ensures result == m / length(m) * length(m)\n{\n  return m\n}\n"

-- A choice whose parts take finitely many values takes each tag with each of them,
-- and a claim can name such a value.
def notices (step : String) : String :=
  "type Outcome: ok | failed\ntype Shown: nothing | showing(outcome: Outcome)\ntype Step: show | update | leave\n" ++
  "fn step(shown: Shown): Step\n  ensures result != update\n" ++
  "{ return match shown { nothing => show showing => { let previous: Outcome = shown.outcome " ++
  "match previous { ok => " ++ step ++ " failed => leave } } } }\n" ++
  "entry fn run(shown: Shown): Step { return step(shown) }\n" ++
  "entry fn updates(): Step { return update }\n"

#guard firstLine "notices.bm" (notices "leave") == "ok"
#guard firstLine "notices.bm" (notices "update") ==
  "error[K5]: counterexample to the guarantee of `step`: for shown = showing(outcome = ok) the result is update"

def finishes (upToDate : String) : String :=
  "type Outcome: pushed | upToDate\ntype Step: push | finished(outcome: Outcome)\ntype Fetch: ahead | same\n" ++
  "fn stepFor(fetch: Fetch): Step\n  ensures result != finished(outcome = pushed)\n" ++
  "{ return match fetch { ahead => push same => finished(outcome = " ++ upToDate ++ ") } }\n" ++
  "entry fn run(fetch: Fetch): Outcome { let step: Step = stepFor(fetch) " ++
  "return match step { push => pushed finished => step.outcome } }\n" ++
  "entry fn current(): Outcome { return upToDate }\n"

#guard firstLine "finishes.bm" (finishes "upToDate") == "ok"
#guard firstLine "finishes.bm" (finishes "pushed") ==
  "error[K5]: counterexample to the guarantee of `stepFor`: for fetch = same the result is finished(outcome = pushed)"
-- A tag's parts are named as the choice declares them.
#guard (firstLine "finishes.bm" ((finishes "upToDate").replace "finished(outcome = pushed)\n" "finished(result = pushed)\n")).startsWith
  "error[K2]"

-- A record of finitely many values takes each combination of its parts.
def policies (four : String) : String :=
  "type Minute: int in 0..<60\ntype Rate: one | four\ntype Delay: short | long\ntype Policy: (rate: Rate, delay: Delay)\n" ++
  "fn length(policy: Policy): Minute\n  ensures result >= 15\n" ++
  "{ let rate: Rate = policy.rate let delay: Delay = policy.delay return match rate { one => 59 " ++
  "four => match delay { short => " ++ four ++ " long => 15 } } }\n" ++
  "entry fn run(policy: Policy): Minute { return length(policy) }\n"

#guard firstLine "policies.bm" (policies "15") == "ok"
#guard firstLine "policies.bm" (policies "14") ==
  "error[K5]: counterexample to the guarantee of `length`: for policy = (rate = four, delay = short) the result is 14"

-- A type that holds itself has no finite set of values.
#guard firstLine "path.bm"
  ("type Path: stop | step(rest: Path)\nfn same(path: Path): Path\n  ensures result == path\n" ++
   "{ return match path { stop => path step => path.rest } }\n" ++
   "entry fn run(path: Path): Path { return same(path) }\n") ==
  "error[K5]: cannot prove this guarantee of `same`: a parameter takes too many values to run the function on each; give it a type with a range or with choices"

-- A guarantee owed only `when` a condition holds, with `and` and `or`: a failed
-- retry always notifies, a rule no one function writes.
def alerts (levels : String) (rule : String := "result == show or result == update when attempt == retry and outcome == failed") : String :=
  "type Outcome: ok | failed\ntype Attempt: first | retry\ntype Level: quiet | notify\ntype Step: show | update | leave\n" ++
  "fn level(attempt: Attempt, outcome: Outcome): Level\n" ++
  "{ return match outcome { ok => quiet failed => match attempt { " ++ levels ++ " } } }\n" ++
  "fn notice(outcome: Outcome): Step { return match outcome { ok => show failed => update } }\n" ++
  "fn step(attempt: Attempt, outcome: Outcome): Step\n  ensures " ++ rule ++ "\n" ++
  "{ let level: Level = level(attempt, outcome) return match level { quiet => leave notify => notice(outcome) } }\n" ++
  "entry fn run(attempt: Attempt, outcome: Outcome): Step { return step(attempt, outcome) }\n"

#guard firstLine "alerts.bm" (alerts "first => quiet retry => notify") == "ok"
#guard firstLine "alerts.bm" (alerts "first => notify retry => quiet") ==
  "error[K5]: counterexample to the guarantee of `step`: for attempt = retry, outcome = failed the result is leave"
-- `and` binds tighter than `or`: this says a failure, or a retry that is no
-- failure, is never left alone, and a first failure is.
#guard firstLine "alerts.bm" (alerts "first => quiet retry => notify" "result != leave when outcome == failed or attempt == retry and outcome == ok") ==
  "error[K5]: counterexample to the guarantee of `step`: for attempt = first, outcome = failed the result is leave"
-- Where the condition does not hold, nothing is owed.
#guard firstLine "alerts.bm" (alerts "first => quiet retry => notify" "result != leave when attempt == retry and outcome == failed") == "ok"
-- Sides that do not compare fail the guarantee, even in its condition.
#guard firstLine "alerts.bm" (alerts "first => quiet retry => notify" "result != leave when attempt == 1") ==
  "error[K5]: cannot prove this guarantee of `step`: for attempt = first, outcome = ok the result is leave, but the comparison or guard could not be evaluated"
-- A condition's names are checked as a guarantee's are, and values of two types do
-- not compare.
#guard (firstLine "alerts.bm" (alerts "first => quiet retry => notify" "result != leave when attempt == outcome")).startsWith "error[K2]"
#guard (firstLine "alerts.bm" (alerts "first => quiet retry => notify" "result != leave when attempt == later")).startsWith "error[K2]"

-- A condition that leads to a value the body writes as its result restates the body (K7).
#guard firstLine "alerts.bm" (alerts "first => quiet retry => notify" "result == leave when attempt == first") ==
  "error[K7]: this guarantee of `step` restates its body: the body itself returns `leave`, so the condition only copies the way there"
#guard firstLine "copies.bm"
  ("type Attempt: first | retry\ntype Level: quiet | notify\nfn level(attempt: Attempt): Level\n" ++
   "  ensures result == notify when attempt == retry\n" ++
   "{ return match attempt { first => quiet retry => notify } }\n" ++
   "entry fn run(attempt: Attempt): Level { return level(attempt) }\n") ==
  "error[K7]: this guarantee of `level` restates its body: the body itself returns `notify`, so the condition only copies the way there"
-- Without a condition, a guarantee that the result is a value is no copy.
#guard (firstLine "alerts.bm" (alerts "first => quiet retry => notify" "result == leave")).startsWith "error[K5]"

def textField (expected : String) : String :=
  "type Name: string type Mode: first | second type User: (name: Name) " ++
  "fn greet(mode: Mode): User ensures result.name == \"" ++ expected ++ "\" " ++
  "{ return match mode { first => (name = \"Ada\") second => (name = \"Ada\") } } " ++
  "entry fn run(mode: Mode): Name { let user: User = greet(mode) return user.name }"

#guard firstLine "text_field.bm" (textField "Ada") == "ok"
#guard (firstLine "text_field.bm" (textField "Grace")).startsWith "error[K5]: counterexample"
#guard firstLine "text_field.bm" ((textField "Grace").replace "== \"Grace\"" "!= \"Grace\"") == "ok"

def choiceField : String :=
  "type Currency: eur | usd type Mode: first | second type Money: (currency: Currency) " ++
  "fn prepare(mode: Mode): Money ensures result.currency == eur when mode == first " ++
  "{ return match mode { first => (currency = eur) second => (currency = usd) } } " ++
  "entry fn run(mode: Mode): Currency { let money: Money = prepare(mode) return money.currency }"

#guard firstLine "choice_field.bm" choiceField == "ok"
#guard (firstLine "choice_field.bm" (choiceField.replace "mode == first" "mode == second")).startsWith
  "error[K5]: counterexample"

def nestedField : String :=
  "type Count: int type Stock: (count: Count) type Order: (stock: Stock) type Mode: one | two " ++
  "fn adjust(mode: Mode): Order ensures result.stock.count >= 1 " ++
  "{ return match mode { one => (stock = (count = 1)) two => (stock = (count = 2)) } } " ++
  "entry fn run(mode: Mode): Count { let order: Order = adjust(mode) return order.stock.count }"

#guard firstLine "nested_field.bm" nestedField == "ok"
#guard (firstLine "nested_field.bm" (nestedField.replace "count >= 1" "count >= 2")).startsWith
  "error[K5]: counterexample"

end ButtermilkTest.Claims
