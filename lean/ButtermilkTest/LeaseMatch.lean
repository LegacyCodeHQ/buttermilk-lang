import Buttermilk.LeaseMatch

open Buttermilk

example :
    ((LeaseChoice.noLease : LeaseChoice Int).toSignedWords).observe Int64.toInt = .tag "noLease" [] :=
  LeaseChoice.noLease_observation

example :
    ((LeaseChoice.held 9007199254740993 1700000000).toSignedWords).observe Int64.toInt =
      .tag "held" [("id", .number 9007199254740993), ("expiresAt", .number 1700000000)] :=
  LeaseChoice.held_observation (by decide) (by decide)

example :
    ((LeaseChoice.held 9223372036854775807 (-9223372036854775808)).toSignedWords).observe Int64.toInt =
      .tag "held" [("id", .number 9223372036854775807), ("expiresAt", .number (-9223372036854775808))] :=
  LeaseChoice.held_observation (by decide) (by decide)
