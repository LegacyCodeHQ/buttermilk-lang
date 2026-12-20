import Buttermilk.TransitionSystem

namespace ButtermilkTest.TransitionSystem

inductive Screen | welcome | login | ready | hidden deriving DecidableEq, Repr
open Screen

def setup : Buttermilk.TransitionSystem Screen String where
  initial := [welcome, welcome]
  next
    | welcome => [("continue", login), ("skip", login)]
    | login => [("back", welcome), ("finish", ready)]
    | _ => []

#guard setup.explore 0 == [welcome]
#guard setup.explore 1 == [welcome, login]
#guard setup.explore 2 == [welcome, login, ready]
#guard setup.explore 6 == setup.explore 2
#guard !setup.certifies 1 (· != hidden)
#guard setup.certifies 2 (· != hidden)
#guard !setup.certifies 2 (· != ready)

example (s : Screen) (h : setup.Reachable s) : s ≠ hidden := by
  have safe := setup.certifies_sound 2 (· != hidden) (by decide) h
  simpa using safe

end ButtermilkTest.TransitionSystem
