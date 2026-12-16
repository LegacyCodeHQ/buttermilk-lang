import ButtermilkText

/-!
# What the commands say

`buttermilk check` from a file's text to its output and exit code.
-/

namespace ButtermilkTest.Command

open Buttermilk ButtermilkText

-- A valid file: nothing printed, exit 0.
#guard checkCommand "type Celsius: int\ntype HTTPServer: int" ==
  { stdout := "", stderr := "", exit := 0 }

-- A reading error: only that one, exit 1, even with rule errors before it.
#guard checkCommand "type celsius: Kelvin\ntype Kelvin int" ==
  { stdout := "",
    stderr := "error[P3]: expected `:` after the type's name\n  at 2:13\n  found: `int`\n  write: type Kelvin: int",
    exit := 1 }

-- Rule errors: every one, T1 before T3, a blank line between them, exit 1.
#guard checkCommand "type celsius: Kelvin" ==
  { stdout := "",
    stderr := "error[T1]: a type must be stored as a primitive\n  at 1:15\n  found: `Kelvin`\n  write: int" ++
      "\n\n" ++
      "error[T3]: a type name must start with an uppercase letter\n  at 1:6\n  found: `c` in `celsius`\n  write: a name starting with A–Z",
    exit := 1 }

-- `ast` prints the AST of a file that reads, even one the checker refuses.
#guard (astCommand "type celsius: Kelvin").exit == 0
#guard (astCommand "type celsius: Kelvin").stderr == ""

end ButtermilkTest.Command
