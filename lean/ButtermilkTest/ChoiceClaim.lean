import ButtermilkTest.Verification
import ButtermilkText.Command

/-! A guarantee about the choice returned (notebook:
reference/verification#a-guarantee-about-the-choice-returned). -/

namespace ButtermilkTest.Verification

open ButtermilkText

/-- A program that uses all it declares. `f` calls what promises `inner`, promises `promise` and has the body `body`. -/
private def shows (promise body : String) (inner := "result != onTrack when launch.day < expected") : String :=
  "type Day: int op Day: < type State: planned | launched(on: Day) type Work: some | none op Work: == " ++
  "type Launch: (day: Day, state: State) type Days: list<Day> " ++
  "type Status: atRisk | onTrack | ready | gone | moved(to: Day) op Status: == " ++
  "fn planned(launch: Launch, work: Work, expected: Day): Status ensures " ++ inner ++
  " { return if launch.day < expected { atRisk } else { if work == some { onTrack } else { ready } } } " ++
  "fn f(launch: Launch, work: Work, expected: Day, days: Days): Status ensures " ++ promise ++
  " { let last: Day = for day in days with x = expected { if x < day { day } else { x } } " ++ body ++ " } " ++
  "fn other(work: Work, day: Day): Status { return if work == some { gone } else { moved(to = day) } } " ++
  "fn seen(status: Status, day: Day): Day { return match status { atRisk => day onTrack => day ready => day gone => day moved => status.to } } " ++
  "fn went(launch: Launch): Day { return match launch.state { planned => launch.day launched => launch.state.on } } " ++
  "entry fn run(launch: Launch, work: Work, expected: Day, days: Days): Day { " ++
  "return if planned(launch, work, went(launch)) == ready { seen(other(work, expected), expected) } else { seen(f(launch, work, expected, days), expected) } }"

private def late := "result != onTrack when launch.day < expected"
private def call := "planned(launch, work, expected)"
/-- `last` is used in a branch of its own. -/
private def using_ (value : String) := "return if expected < last { atRisk } else { " ++ value ++ " }"

-- Passed on as it is, by an arm, a local, and beside choices written out.
#guard ids (shows late (using_ call)) == []
#guard ids (shows late (using_ ("match launch.state { planned => " ++ call ++ " launched => gone }"))) == []
#guard ids (shows late ("let s: Status = " ++ call ++ " return if expected < last { atRisk } else { s }")) == []
#guard ids (shows late (using_ ("if work == some { " ++ call ++ " } else { moved(to = last) }"))) == []
#guard ids (shows late (using_ ("match launch.state { planned => " ++ call ++ " launched => onTrack }"))) == ["K5"]
#guard ids (shows late (using_ "planned(launch, work, last)")) == ["K5"]
#guard ids (shows "result != ready when launch.day < expected" (using_ call)) == ["K5"]
#guard ids (shows "result != onTrack" (using_ call)) == ["K5"]
#guard ids (shows "result != onTrack when launch.day == expected" (using_ call)) == ["K5"]

-- A condition that says more than the called function's, and a branch that shows it.
#guard ids (shows "result != onTrack when launch.day < expected and work == some" (using_ call)) == []
#guard ids (shows "result != onTrack when launch.day < expected or work == some" (using_ call)) == ["K5"]
#guard ids (shows "result != onTrack" (using_ ("if launch.day < expected { " ++ call ++ " } else { ready }"))) == []
#guard ids (shows "result != onTrack" (using_ ("if launch.day < expected { ready } else { " ++ call ++ " }"))) == ["K5"]

-- What a function writes itself, under a condition on another choice.
#guard ids (shows late (using_ call) "result != onTrack when work == none") == ["K5"]
#guard ids (shows "result != onTrack when work == none" (using_ call) "result != onTrack when work == none") == []
#guard ids (shows late (using_ call) "result != ready when work == none") == ["K5", "K5"]

-- Several choices together.
private def neither := "result != onTrack and result != ready when launch.day < expected"
#guard ids (shows late (using_ call) neither) == []
#guard ids (shows neither (using_ call) neither) == []
#guard ids (shows neither (using_ call)) == ["K5"]
#guard ids (shows "result != onTrack or result != ready when launch.day < expected" (using_ call) neither) == []
#guard ids (shows "result == atRisk or result == gone when launch.day < expected" ("return if expected < last { " ++ call ++ " } else { " ++ call ++ " }") neither) == ["K5"]

-- A value a branch shows is not the choice.
#guard ids (shows "result != ready" ("let s: Status = " ++ call ++ " return if expected < last or s == ready { atRisk } else { s }")) == []
#guard ids (shows "result != ready" ("let s: Status = " ++ call ++ " return if expected < last or s == onTrack { atRisk } else { s }")) == ["K5"]

-- A fold that starts with a choice allowed and keeps to them.
private def folded (start turn : String) := "return for day in days with s = " ++ start ++ " { if last < day { " ++ turn ++ " } else { s } }"
#guard ids (shows late (folded call "atRisk")) == []
#guard ids (shows late (folded "gone" call)) == []
#guard ids (shows late (folded call "onTrack")) == ["K5"]
#guard ids (shows late (folded "onTrack" call)) == ["K5"]

-- A choice named alone is that choice, whatever its parts hold.
private def split_ (promise : String) (day := "int") (more := "") : String :=
  "type Day: " ++ day ++ " op Day: < type Slack: none | spare(day: Day) | late(day: Day) type Has: yes | no " ++
  "fn slack(last: Day, day: Day): Slack ensures " ++ promise ++ " { return if day < last { late(day = last) } else { spare(day = day) } } " ++
  "fn pick(has: Has, last: Day, day: Day): Slack " ++ more ++ " { return match has { yes => slack(last, day) no => none } } " ++
  "entry fn run(has: Has, last: Day, day: Day): Slack { return pick(has, last, day) }"
#guard ids (split_ "result != spare when day < last") == []
#guard ids (split_ "result != late when last <= day") == []
#guard ids (split_ "result != none") == []
#guard ids (split_ "result == spare or result == late") == []
#guard ids (split_ "result != late when day < last") == ["K5"]
#guard ids (split_ "result != spare") == ["K5"]
#guard ids (split_ "result == late when day < last") == ["K7"]
-- Passed on by a caller.
#guard ids (split_ "result != spare when day < last" "int" "ensures result != spare when day < last") == []
#guard ids (split_ "result != spare when day < last" "int" "ensures result != late when day < last") == ["K5"]
-- It means the same where every input is run.
#guard ids (split_ "result != spare when day < last" "int in 0..<9") == []
#guard ids (split_ "result == spare or result == late" "int in 0..<9") == []
#guard ids (split_ "result != late when day < last" "int in 0..<9") == ["K5"]
#guard ids (split_ "result != late" "int in 0..<9") == ["K5"]
#guard ids (split_ "result == late when day < last" "int in 0..<9") == ["K7"]

-- In a condition it is that choice too, on either side. Inside a value it is refused: a value is compared with all it holds.
private def wraps (promise : String) : String :=
  "type Day: int in 0..<9 type In: here | moved(day: Day) type Out: got(what: In) | lost(what: In) " ++
  "fn wrap(what: In): Out ensures " ++ promise ++ " { return match what { here => got(what = what) moved => lost(what = what) } } " ++
  "entry fn run(what: In): Out { return wrap(what) }"
#guard ids (wraps "result != lost when what == here") == []
#guard ids (wraps "result != got when what == moved") == []
#guard ids (wraps "result != lost when what == moved") == ["K5"]
#guard ids (wraps "result != lost when moved == what") == ["K5"]
#guard ids (wraps "result != lost(what = here)") == []
#guard ids (wraps "result != got(what = here)") == ["K5"]
#guard ids (wraps "result != got(what = moved)") == ["K2"]

-- A guarantee still restates no body.
#guard ids (shows "result == atRisk when launch.day < expected" (using_ call)) == ["K7"]

/-- A matching item establishes an allowed tag even when the fold starts free.
An unrelated item must preserve the result already established. -/
private def bookingFold (overlap otherwise : String) : String :=
  "type Item: int op Item: == type Minute: int op Minute: < " ++
  "type Window: (item: Item, start: Minute, end: Minute) type Windows: list<Window> " ++
  "type Availability: free | occupied " ++
  "fn availability(windows: Windows, request: Window): Availability " ++
  "ensures result != free for current in windows when current.item == request.item and " ++
  "current.start < request.end and request.start < current.end " ++
  "{ return for current in windows with status = free { " ++
  "if current.item == request.item and current.start < request.end and request.start < current.end " ++
  "{ " ++ overlap ++ " } else { " ++ otherwise ++ " } } } " ++
  "entry fn checkBooking(windows: Windows, request: Window): Availability " ++
  "{ return availability(windows, request) }"

#guard ids (bookingFold "occupied" "status") == []
#guard (ids (bookingFold "occupied" "free")).contains "K5"
#guard ids ((bookingFold "occupied" "status").replace
  "and request.start < current.end { occupied }" "and current.end < request.start { occupied }") == ["K5"]

/-- The booking decision can rule out the helper's free arm for an overlapping item. -/
private def bookingDecision (busy available list : String) : String :=
  (bookingFold "occupied" "status").replace
    "entry fn checkBooking(windows: Windows, request: Window): Availability { return availability(windows, request) }"
    ("op Minute: <= op Availability: == type Decision: invalid | waitlisted | confirmed " ++
      "fn book(windows: Windows, other: Windows, request: Window): Decision " ++
      "ensures result != confirmed for current in windows when current.item == request.item and " ++
      "current.start < request.end and request.start < current.end " ++
      "{ let checked: Availability = availability(" ++ (if list == "windows" then "other" else "windows") ++ ", request) " ++
      "return if request.end <= request.start or checked == free { invalid } else { " ++
      "let status: Availability = availability(" ++ list ++ ", request) " ++
      "match status { occupied => " ++ busy ++ " free => " ++ available ++ " } } } " ++
      "entry fn checkBooking(windows: Windows, other: Windows, request: Window): Decision " ++
      "{ return book(windows, other, request) }")

#guard ids (bookingDecision "waitlisted" "confirmed" "windows") == []
#guard ids (bookingDecision "confirmed" "waitlisted" "windows") == ["K5"]
#guard ids (bookingDecision "waitlisted" "confirmed" "other") == ["K5"]

end ButtermilkTest.Verification
