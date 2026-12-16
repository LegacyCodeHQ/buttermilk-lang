# Buttermilk for Cursor and VS Code

- **Coloring** from Buttermilk's tree-sitter grammar and its highlighting queries
  (`tree-sitter-buttermilk/`), through semantic tokens, so there is no second
  grammar to keep in step with the language.
- **Errors** from `buttermilk check`, shortly after each change, each with the
  fix it suggests.
- **Formatting** from `buttermilk fmt`, the default formatter for `.bm` files, so
  Format Document and format on save give the canonical layout.

Errors and formatting run the `buttermilk` command, which is the language: the
`buttermilk.path` setting, else `lean/.lake/build/bin/buttermilk` in an open folder
of this repository (`make lean` builds it), else the one on your PATH.

From the repository root:

```bash
npm run vscode:package        # editors/vscode/buttermilk.vsix
code --install-extension editors/vscode/buttermilk.vsix
cursor --install-extension editors/vscode/buttermilk.vsix
```

`make editors` runs its tests, against the real `buttermilk` command.
