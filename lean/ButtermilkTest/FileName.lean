import Buttermilk

/-!
# File names

N1: which stems are snake_case, and what the error suggests.
-/

namespace ButtermilkTest.FileName

open Buttermilk

#guard fileNameErrors "points" == []
#guard fileNameErrors "my_points" == []
#guard fileNameErrors "points2" == []
#guard fileNameErrors "a" == []

#guard (fileNameErrors "my-points").map (·.id) == [.N1]
#guard (fileNameErrors "MyPoints").map (·.id) == [.N1]
#guard (fileNameErrors "my points").map (·.id) == [.N1]
#guard (fileNameErrors "_points").map (·.id) == [.N1]
#guard (fileNameErrors "2d").map (·.id) == [.N1]
#guard (fileNameErrors "").map (·.id) == [.N1]

#guard toSnakeCase "my-points" == "my_points"
#guard toSnakeCase "myPoints" == "my_points"
#guard toSnakeCase "MyPoints" == "my_points"
#guard toSnakeCase "my points" == "my_points"
#guard toSnakeCase "my_Points" == "my_points"

#guard (fileNameErrors "myPoints").map (·.fix) == ["rename it to `my_points.bm`"]
#guard (fileNameErrors "2d").map (·.fix) ==
  ["rename it to start with a–z, then only a–z, 0–9 and `_`"]

end ButtermilkTest.FileName
