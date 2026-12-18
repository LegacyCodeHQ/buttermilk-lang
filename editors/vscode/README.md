# Buttermilk for Cursor and VS Code

**Public Preview.** Open a `.bm` file to see Buttermilk syntax coloring.
For language-server features, install the
[Buttermilk CLI](https://github.com/LegacyCodeHQ/buttermilk-lang/releases/tag/buttermilk%2Fv0.0.1)
and add it to your PATH or set `buttermilk.path` to its executable.

- **Coloring** from Buttermilk's tree-sitter grammar and its highlighting queries
  (`tree-sitter-buttermilk/`), through semantic tokens, so there is no second
  grammar to keep in step with the language.
- **Errors, formatting, highlight, go to definition and type definition,
  references, rename, hover and inlay hints** from `buttermilk lsp`, the language server built
  into the `buttermilk` command (notebook: reference/editors). `src/lsp.cjs` talks to
  it; `src/extension.cjs` passes VS Code's questions on and shows the answers.
  Formatting is the default for `.bm` files, so Format Document and format on save
  give the canonical layout.
- **Contracts the verifier checks** (`requires` and `ensures`): a call that cannot
  meet a requirement is an error that points at the clause it broke, and each check
  the verifier proves is marked `✓` with the range that proved it. **Buttermilk:
  Show Verifier Facts** opens a panel beside the editor, like Lean's infoview: what
  the verifier knows after the cursor's line, and the checks on it.

The server is the `buttermilk` command, which is the language: the
`buttermilk.path` setting, else `lean/.lake/build/bin/buttermilk` in an open folder
of this repository (`make lean` builds it), else the one on your PATH.

From the repository root:

```bash
npm run vscode:package        # editors/vscode/dist/buttermilk.vsix
code --install-extension editors/vscode/dist/buttermilk.vsix
cursor --install-extension editors/vscode/dist/buttermilk.vsix
```

`make editors` runs its tests: the coloring, and `editors/lsp.test.mjs`, which talks
to the real server through `src/lsp.cjs`.

## Open VSX releases

Register a GitHub Actions trusted publisher for `legacycodehq.buttermilk` in
Open VSX. Use repository owner `LegacyCodeHQ`, repository `buttermilk-lang`,
workflow `open-vsx-release.yml`, and environment `open-vsx`.

Push an `open-vsx/v<version>` tag matching this package's version to build and
publish the VSIX. A manual run of the workflow builds and checks the VSIX for
inspection. Publishing uses GitHub's OIDC token through `ovsx --trusted-publishing`.
