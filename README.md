<p align="center">
  <img src="docs/assets/readme-header.svg" width="830" alt="Buttermilk. An anti-slop language for humans and agents to write code you can maintain. Works with your language, libraries and framework.">
</p>

<p align="center">
  <a href="#get-started">Get started</a> ·
  <a href="notebook/index.md">Language notebook</a> ·
  <a href="https://github.com/LegacyCodeHQ/buttermilk-lang/releases">Releases</a> ·
  <a href="dev/development.md">Contributing</a>
</p>

> [!WARNING]
> I’m building Buttermilk in public. This preview is a tracer bullet for the
> language and the features I’m building. It isn’t ready for production yet.

## Get started

### CLI and language server

Install with Homebrew.

```sh
brew install legacycodehq/tap/buttermilk
```

For a manual install, download the CLI archive for your operating system and
CPU from [GitHub Releases](https://github.com/LegacyCodeHQ/buttermilk-lang/releases).
Extract it, keep the bundled `std/` directory next to the executable, and add the
extracted directory to your PATH. The same executable provides `buttermilk lsp`.
See the [CLI installation guide](lean/INSTALL.md) for details.

### Try a function contract

Save this as `stock.bm`.

```text
type Stock: int
op Stock: -

fn removeOne(stock: Stock): Stock
  requires stock > 0
  ensures result >= 0
{
  return stock - 1
}

entry fn run(): Stock {
  return removeOne(5)
}
```

```sh
buttermilk check stock.bm
```

The check passes. Change `removeOne(5)` to `removeOne(0)` and run it again.
The compiler rejects the call because it violates `stock > 0`. The verifier
also checks that the result is non-negative for every permitted input.

### Editor extensions

Install the CLI first for diagnostics, formatting, and other language-server features.

| Editor | Install |
| --- | --- |
| VS Code | Install [Buttermilk from the Visual Studio Marketplace](https://marketplace.visualstudio.com/items?itemName=legacycodehq.buttermilk). |
| Cursor | Install [Buttermilk from Open VSX](https://open-vsx.org/extension/legacycodehq/buttermilk). |
| Zed | From a checkout, run **zed: install dev extension** and choose `editors/zed`. See the [Zed setup guide](editors/zed/README.md). |

VS Code and Cursor find the CLI on your PATH or through the `buttermilk.path`
setting. Zed uses the CLI on your PATH outside the Buttermilk repository.

### Code generators

From the [Buttermilk Targets release](https://github.com/LegacyCodeHQ/buttermilk-lang/releases?q=buttermilk-targets&expanded=true),
download the generator for your target language. TypeScript runs on Node.js,
Go ships as a binary for your operating system and CPU, and Java runs on
Java 21 or later. The Rust, Swift and Dart generators run from a checkout, with
Cargo, SwiftPM and Dart; they have no download yet. See the [target installation guide](targets/INSTALL.md)
for the commands and runtime requirements.

### Tree-sitter grammar

To integrate the grammar in a Node.js tool, install it with npm.

```sh
npm install tree-sitter @legacycodehq/tree-sitter-buttermilk
```

The [grammar guide](tree-sitter-buttermilk/README.md) covers native build
requirements, WebAssembly, and a parser example.

## Why Buttermilk?

When humans and agents edit the same codebase, both need to see the rules an
edit must preserve. Buttermilk puts those rules in the code as named types,
function contracts, and explicit platform dependencies. The compiler checks
them whenever the code changes.

## How it works

![Buttermilk source goes through the compiler to produce checked IR. Separate code generators consume that IR for TypeScript, Go, and Java.](docs/assets/how-it-works.svg)

Buttermilk lets you give values their own types, state what functions require
and guarantee, and declare how your code talks to the outside world.
Run `buttermilk ir` to emit a checked intermediate representation (IR).
Choose the generator for your stack, then implement the platform operations
you declared in Buttermilk using your existing libraries and framework.

The [language notebook](notebook/index.md) explains the design, and the
[Lean specification](lean/Buttermilk.lean) defines the language’s semantics.

## Limitations

See the [dated strengths and limitations assessment](docs/limitations.md) for
current trade-offs and follow-up work.

## Contributing

The [development guide](dev/development.md) covers setup, repository layout,
checks, release workflows, and how to change the language.

## License

[Apache License, Version 2.0](LICENSE). See the
[development guide](dev/development.md#license) for third-party notices.

Copyright (c) 2026-present, Legacy Code Headquarters (OPC) Private Limited. All
rights reserved.
