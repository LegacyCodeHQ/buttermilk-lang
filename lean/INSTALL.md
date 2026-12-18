# Buttermilk CLI and language server

Extract the archive for your operating system and processor. Add the extracted
directory to your PATH or configure your editor with the full path to
`buttermilk` (`buttermilk.exe` on Windows). Keep the `std/` directory next to
the executable so it can find the standard library.

Check, format, or emit IR for a Buttermilk file using the command line.

```sh
buttermilk check example.bm
buttermilk fmt example.bm
buttermilk ir example.bm
```

Editor clients start the same executable with `buttermilk lsp` and communicate
using the Language Server Protocol over standard input and output.

Buttermilk is licensed under Apache-2.0. Release archives include the project
license and separate Lean and third-party license notices.
