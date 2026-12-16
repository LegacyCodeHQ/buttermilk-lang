# Buttermilk for Cursor and VS Code

Colors `.bm` files with Buttermilk's tree-sitter grammar and its highlighting
queries (`tree-sitter-buttermilk/`), through semantic tokens, so there is no
second grammar to keep in step with the language.

From the repository root:

```bash
npm run vscode:package        # editors/vscode/buttermilk.vsix
cursor --install-extension editors/vscode/buttermilk.vsix
code --install-extension editors/vscode/buttermilk.vsix
```

`make check` runs its tests (`npm run vscode:test`).
