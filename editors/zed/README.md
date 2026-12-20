# Buttermilk for Zed

- **Coloring** from Buttermilk's tree-sitter grammar. Zed builds the grammar from its
  generated parser at the commit `extension.toml` pins, and reads the highlighting
  queries from `languages/buttermilk/`, a copy of the grammar's.
- **Outline** from the grammar's `queries/outline.scm`, copied to `languages/buttermilk/`:
  the file's declarations, a type's parts and choices, a platform's types and operations.
- **Errors, formatting, highlight, go to definition, references, rename, hover and inlay hints**
  from `buttermilk lsp`, the language server built into the `buttermilk` command
  (notebook: reference/editors). `src/lib.rs` starts it: the executable that
  `lsp.buttermilk.binary.path` in Zed's settings names; else, in the Buttermilk
  repository, the repository's own build, `lean/.lake/build/bin/buttermilk`
  (`make lean` builds it); else `buttermilk` from the PATH.

Install it from Zed: **zed: install dev extension**, then choose this folder. Zed
builds `src/lib.rs` with Rust (rustup, and the `wasm32-wasip2` target), and fetches
the pinned commit from the public GitHub repository over HTTPS. Settings
that suit Buttermilk are in the notebook: reference/plugins.

`make editors` checks it: the copied queries must match the grammar's, a grammar
changed since the pinned commit is reported as drift, and `editors/lsp.test.mjs`
tests the server it starts. To follow the grammar, pin a newer commit on `main`.
