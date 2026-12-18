# Editor plugins

**Status:** Decided

How to set up each editor for Buttermilk. What the editors are told comes from
`buttermilk lsp` ([Editors](./editors)) and the
[tree-sitter grammar](./tree-sitter); this page is only about each editor.

## Zed

The extension is in `editors/zed/`. It colors `.bm` files with the grammar and starts
`buttermilk lsp` for errors, formatting, highlight, go to definition, references,
rename and hover. Its outline (**outline: toggle**, cmd-shift-O) lists the file's
declarations.

### Install

1. Build `buttermilk`: `make lean`.
2. In Zed, run **zed: install dev extension** and choose `editors/zed`. Zed needs
   Rust (rustup) with the `wasm32-wasip2` target, and SSH access to the repository.
3. Open the `buttermilk-lang` folder, then any `.bm` file.

After the grammar changes, uninstall the extension and install it again.

### Settings

Turn off Zed's selection highlight in `~/.config/zed/settings.json`:

```json
{
  "selection_highlight": false
}
```

With it on, selecting text boxes every match of the same text, so clicking `+`
boxes every `+` in the file, including those of other types. The language
server's own highlight already shows only the uses that refer to the same
declaration.

Zed has no way to set this for Buttermilk alone: an extension cannot change it,
and it cannot be set per language. Turning it off affects every language:

| Changes                                           | Stays the same                          |
| ------------------------------------------------- | --------------------------------------- |
| Selecting text no longer boxes the same text elsewhere | A language server's highlight of a name's uses |
|                                                   | Find references, go to definition, rename |
|                                                   | Search: cmd-F still finds every match    |

Inlay hints ([Editors](./editors#inlay-hints)) are off in Zed until turned on. Zed
can turn them on for Buttermilk alone:

```json
{
  "languages": {
    "Buttermilk": {
      "inlay_hints": { "enabled": true }
    }
  }
}
```

## VS Code and Cursor

The extension is in `editors/vscode/`. It colors `.bm` files with the grammar and
starts `buttermilk lsp` for everything else, as Zed does: errors, formatting,
highlight, go to definition and type definition, references, rename, hover and
inlay hints, which VS Code shows without setup.

### Install

1. Build `buttermilk`: `make lean`.
2. From the repository root, `npm run vscode:package`, then
   `code --install-extension editors/vscode/dist/buttermilk.vsix` (or `cursor`).
3. Open the `buttermilk-lang` folder, then any `.bm` file.

The `buttermilk.path` setting points it at another `buttermilk`. After the server
is rebuilt, or the extension reinstalled, run **Developer: Reload Window**: until
then the window keeps the old one, since the version is the same.

### Verifier facts

**Buttermilk: Show Verifier Facts**, from the command palette, opens a panel beside
the editor, as Lean's infoview does. It follows the cursor. It shows what the
[verifier](./verification) knows after the cursor's line, each name with its range
(`x`: at least 1), and each check on that line, proved or not. Zed has no such
panel; there the proved marks and errors show the same checks.
