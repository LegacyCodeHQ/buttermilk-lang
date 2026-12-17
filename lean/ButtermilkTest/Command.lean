import ButtermilkText

/-!
# What the commands say

`buttermilk check` and `ir` from a file's name and text to its output and exit code.
-/

namespace ButtermilkTest.Command

open Buttermilk ButtermilkText

-- A valid file: nothing printed, exit 0.
#guard checkCommand "points.bm" ("type Celsius: int\nentry fn main(): ExitCode needs { Console } {\n" ++
    "  let t: Celsius = 1\n  Console.print(t)\n  return 0\n}" ++ "\nplatform Console {\n  fn print(value: any): unit\n}" ++
    "\nplatform Process {\n  out type ExitCode: int\n}") ==
  { stdout := "", stderr := "", exit := 0 }

-- A reading error: only that one, exit 1, even with rule errors before it.
#guard checkCommand "points.bm" "type celsius: Kelvin\ntype Kelvin int" ==
  { stdout := "",
    stderr := "error[P3]: expected `:` after the type's name\n  at 2:13\n  found: `int`\n  write: type Kelvin: int",
    exit := 1 }

-- Rule errors: every one, T1 before T3, then what is unused (U1, U13), a blank line between them, exit 1.
#guard checkCommand "points.bm" "type celsius: Kelvin" ==
  { stdout := "",
    stderr := "error[T1]: a type must be stored as a primitive\n  at 1:15\n  found: `Kelvin`\n  write: int" ++
      "\n\n" ++
      "error[T3]: a type name must start with an uppercase letter\n  at 1:6\n  found: `c` in `celsius`\n  write: a name starting with A–Z" ++
      "\n\n" ++
      "error[U1]: type `celsius` is never used\n  at 1:6\n  found: `celsius`\n  write: use it, or remove it" ++
      "\n\n" ++
      "error[U13]: the program has no entry point, so nothing in it is used\n  at 1:21\n  found: end of file\n" ++
      "  write: mark a function the platform calls `entry`: `entry fn main(): ExitCode`",
    exit := 1 }

-- A file name that is not snake_case: only N1, before the text is read.
#guard checkCommand "my-points.bm" "type celsius: Kelvin" ==
  { stdout := "",
    stderr := "error[N1]: file name `my-points.bm` is not snake_case\n  at 1:1\n  found: `my-points.bm`\n  write: rename it to `my_points.bm`",
    exit := 1 }
#guard (irCommand "MyPoints.bm" "").stderr.endsWith "rename it to `my_points.bm`"
#guard (irCommand "2d.bm" "").stderr.endsWith "rename it to start with a–z, then only a–z, 0–9 and `_`"

-- `ast` prints the AST of a file that reads, even one the checker refuses.
#guard (astCommand "type celsius: Kelvin").exit == 0
#guard (astCommand "type celsius: Kelvin").stderr == ""

end ButtermilkTest.Command
