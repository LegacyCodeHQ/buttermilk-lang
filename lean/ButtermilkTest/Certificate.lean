import Buttermilk.Certificate

namespace ButtermilkTest.Certificate
open Buttermilk

def next (n : Nat) : List (String × Nat) :=
  [("stay", n), ("advance", n+1)]

#guard certifyRoutes next 0 1 [(0, []), (1, ["advance"])]
#guard !certifyRoutes next 0 1 [(0, [])]
#guard !certifyRoutes next 0 1 [(0, []), (1, ["stay"])]
#guard !certifyRoutes next 0 0 [(0, []), (1, ["advance"])]
#guard !certifyRoutes next 0 2 [(0, []), (1, ["advance"])]
#guard !certifyRoutes next 0 0 []
end ButtermilkTest.Certificate
