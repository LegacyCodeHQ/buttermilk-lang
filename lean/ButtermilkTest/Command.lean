import ButtermilkText

/-!
# What the commands say

`buttermilk check` from a file's text to its output and exit code.
-/

namespace ButtermilkTest.Command

open Buttermilk ButtermilkText

-- A valid file: nothing printed, exit 0.
#guard checkCommand "type Celsius: u8\ntype HTTPServer: u8" ==
  { stdout := "", stderr := "", exit := 0 }

-- A reading error: only that one, exit 1, even with rule errors before it.
#guard checkCommand "type celsius: Kelvin\ntype Kelvin u8" ==
  { stdout := "",
    stderr := "error[P3]: expected `:` after the type's name\n  at 2:13\n  found: `u8`\n  write: type Kelvin: u8",
    exit := 1 }

-- Rule errors: every one, in the order written, a blank line between them, exit 1.
#guard checkCommand "type celsius: Kelvin" ==
  { stdout := "",
    stderr := "error[T3]: a type name must start with an uppercase letter\n  at 1:6\n  found: `c` in `celsius`\n  write: a name starting with A–Z" ++
      "\n\n" ++
      "error[T1]: a type must be stored as a primitive\n  at 1:15\n  found: `Kelvin`\n  write: type celsius: u8",
    exit := 1 }

-- `ast` prints the AST of a file that reads, even one the checker refuses.
#guard (astCommand "type celsius: Kelvin").exit == 0
#guard (astCommand "type celsius: Kelvin").stderr == ""

end ButtermilkTest.Command
