# Buttermilk Targets

Install the [Buttermilk CLI](https://github.com/LegacyCodeHQ/buttermilk-lang/releases/latest)
or run `brew install legacycodehq/tap/buttermilk`. Use the CLI to write checked IR
from a Buttermilk file.

```sh
buttermilk ir example.bm > example.json
```

Download the generator you want to use. Extract an archive before running its
command. For Java, replace `VERSION` below with the version in the JAR filename.

| Generator | Requirements | Command |
| --- | --- | --- |
| TypeScript | Node.js 22.18+ on the 22.x line, or 24.2+ | `node buttermilk-ts.mjs example.json out` |
| Go | Choose the binary for your OS and CPU | `./buttermilk-go example.json out` |
| Java | Java 21 or later | `java -jar buttermilk-java-VERSION.jar example.json out` |
| Rust | Rust 1.88 or later, from a checkout: there is no download yet | `cargo run --release --manifest-path targets/rust/Cargo.toml -- example.json out` |
| Swift | Swift 6.0 or later, from a checkout: there is no download yet | `swift run -c release --package-path targets/swift buttermilk-swift example.json out` |
| Dart | Dart 3.7 or later, or Flutter with it, from a checkout: there is no download yet | `(cd targets/dart && dart pub get)`, then `dart targets/dart/bin/buttermilk_dart.dart example.json out` |

Each generator writes domain code to `out/generated/`, a test runner to
`out/tests/`, and initial platform implementations to `out/agent/`. Later runs
preserve your existing implementation files in `out/agent/`. Rust writes a Cargo
workspace with the three as crates, and rewrites `out/agent/tests/promises.rs`
on every run. Swift writes one package with the three as modules, and rewrites
`out/agent/promises/` on every run. Dart writes a pub workspace with the three as
packages, and rewrites `out/agent/bin/promises.dart` on every run.

The SHA-256 files in the GitHub Release let you verify your download. Place the
download and its `.sha256` file in the same directory, then run
`shasum -a 256 -c <filename>.sha256` on macOS or
`sha256sum -c <filename>.sha256` on Linux.
