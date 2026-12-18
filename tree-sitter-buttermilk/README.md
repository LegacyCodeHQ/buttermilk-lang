# Tree-sitter Buttermilk

**Public Preview.** This Tree-sitter grammar parses Buttermilk source files
(`.bm`). The grammar follows Buttermilk's Lean reader. Syntax and node names
may change during the preview.

## Node.js

```sh
npm install tree-sitter @legacycodehq/tree-sitter-buttermilk
```

The native Node binding builds at install time and needs Python and a C/C++
toolchain supported by [node-gyp](https://github.com/nodejs/node-gyp#installation).

```js
import Parser from "tree-sitter";
import Buttermilk from "@legacycodehq/tree-sitter-buttermilk";

const parser = new Parser();
parser.setLanguage(Buttermilk);
const tree = parser.parse("type Meters: u8\n");
console.log(tree.rootNode.toString());
```

The package also includes `tree-sitter-buttermilk.wasm` for
WebAssembly-capable Tree-sitter runtimes, along with
`queries/highlights.scm` and `queries/outline.scm`.

## Publishing

The `tree-sitter-buttermilk/v0.0.1` Git tag runs the release checks and builds the
`tree-sitter-buttermilk-npm` workflow artifact. For the initial npm release,
publish the verified `.tgz` from that artifact with an authorized npm account.

```sh
npm publish ./legacycodehq-tree-sitter-buttermilk-0.0.1.tgz --access public
```

Then configure npm Trusted Publishing for `LegacyCodeHQ/buttermilk-lang`,
workflow `tree-sitter-npm-release.yml` and environment
`tree-sitter-buttermilk-npm`. Set the GitHub Actions repository variable
`NPM_TRUSTED_PUBLISHING` to `true` for subsequent releases.

## License

The grammar package is licensed under [Apache-2.0](LICENSE).
The bundled Tree-sitter C headers are licensed under [MIT](LICENSE.tree-sitter).
