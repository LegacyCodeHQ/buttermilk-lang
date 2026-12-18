import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { createHash } from "node:crypto";
import { cpSync, existsSync, mkdirSync, mkdtempSync, readFileSync, readdirSync, rmSync, writeFileSync } from "node:fs";
import { createRequire } from "node:module";
import { tmpdir } from "node:os";
import { basename, dirname, join, resolve } from "node:path";

const [target, version, destination, fixture] = process.argv.slice(2);
if (!["portable", "go"].includes(target) || !/^\d+\.\d+\.\d+$/.test(version ?? "") || !destination || !fixture) {
  throw new Error("usage: node scripts/package-targets.mjs <portable|go> <version> <output-directory> <fixture-directory>");
}

const root = resolve(import.meta.dirname, "..");
const output = resolve(destination);
const input = resolve(fixture, "example.json");
const expected = readFileSync(resolve(fixture, "expected.txt"), "utf8");
const scratch = mkdtempSync(join(tmpdir(), "buttermilk-targets-"));

function run(file, args, options = {}) {
  return execFileSync(file, args, { encoding: "utf8", timeout: 300_000, ...options });
}

function archive(bundle) {
  const archivePath = join(scratch, `${bundle}.tar.gz`);
  const extracted = join(scratch, "extracted");
  const staged = join(scratch, bundle);
  cpSync(join(root, "LICENSE"), join(staged, "LICENSE"));
  cpSync(join(root, "targets", "INSTALL.md"), join(staged, "README.md"));
  mkdirSync(extracted, { recursive: true });
  run("tar", ["-czf", archivePath, "-C", scratch, bundle]);
  run("tar", ["-xzf", archivePath, "-C", extracted]);
  return { archivePath, extracted: join(extracted, bundle) };
}

function ship(file) {
  const name = basename(file);
  const digest = createHash("sha256").update(readFileSync(file)).digest("hex");
  cpSync(file, join(output, name));
  writeFileSync(join(output, `${name}.sha256`), `${digest}  ${name}\n`);
  console.log(`Verified ${name}`);
}

function packageTypeScript() {
  const bundle = `buttermilk-ts-${version}`;
  const staged = join(scratch, bundle);
  const source = join(root, "targets", "typescript");
  const require = createRequire(join(source, "package.json"));
  const compiler = join(dirname(require.resolve("typescript/package.json")), require("typescript/package.json").bin.tsc);
  const tscOptions = ["--strict", "--target", "esnext", "--module", "nodenext", "--types", "node"];
  const compiled = join(scratch, "compiled");
  run(process.execPath, [compiler, ...tscOptions, "--outDir", compiled, "buttermilk-ts.ts"], { cwd: source });
  mkdirSync(staged);
  const javascript = readFileSync(join(compiled, "buttermilk-ts.js"), "utf8");
  writeFileSync(join(staged, "buttermilk-ts.mjs"), `#!/usr/bin/env node\n${javascript}`, { mode: 0o755 });
  const { archivePath, extracted } = archive(bundle);
  const generated = join(scratch, "typescript-output");
  mkdirSync(generated);
  writeFileSync(join(generated, "package.json"), '{"type":"module"}\n');
  run(process.execPath, [join(extracted, "buttermilk-ts.mjs"), input, generated], { cwd: extracted });
  run(process.execPath, [compiler, ...tscOptions, "--noEmit", "--allowImportingTsExtensions", "--verbatimModuleSyntax",
    join(generated, "tests", "run.ts")], { cwd: source });
  assert.equal(run(process.execPath, [join(generated, "tests", "run.ts")], { cwd: generated }), expected);
  ship(archivePath);
}

function packageJava() {
  const source = join(root, "targets", "java");
  const javaBin = process.env.JAVA_HOME ? join(process.env.JAVA_HOME, "bin") : null;
  const java = javaBin ? join(javaBin, "java") : "java";
  const javac = javaBin ? join(javaBin, "javac") : "javac";
  run("./gradlew", ["--quiet", "releaseJar"], { cwd: source });
  const jar = join(scratch, `buttermilk-java-${version}.jar`);
  cpSync(join(source, "build", "libs", "buttermilk-java-release.jar"), jar);
  const generated = join(scratch, "java-output");
  const classes = join(scratch, "java-classes");
  mkdirSync(classes);
  run(java, ["-jar", jar, input, generated], { cwd: scratch });
  const sources = ["generated", "tests"].flatMap((dir) =>
    readdirSync(join(generated, dir)).map((file) => join(generated, dir, file)));
  run(javac, ["-Xlint:all", "-Werror", "-d", classes, ...sources], { cwd: scratch });
  assert.equal(run(java, ["-cp", classes, "tests.TestRunner"], { cwd: scratch }), expected);
  ship(jar);
}

function packageGo() {
  const platform = `${process.platform}-${process.arch}`;
  if (!["darwin-arm64", "darwin-x64", "linux-arm64", "linux-x64"].includes(platform)) {
    throw new Error(`Unsupported Go release platform ${platform}`);
  }
  const bundle = `buttermilk-go-${version}-${platform}`;
  const staged = join(scratch, bundle);
  mkdirSync(staged);
  const cwd = join(root, "targets", "go");
  const env = { ...process.env, CGO_ENABLED: "0" };
  run("go", ["build", "-trimpath", "-o", join(staged, "buttermilk-go"), "."], { cwd, env });
  const goRoot = run("go", ["env", "GOROOT"], { cwd }).trim();
  const goLicense = join(goRoot, "LICENSE");
  cpSync(existsSync(goLicense) ? goLicense : join(dirname(goRoot), "LICENSE"), join(staged, "GO-LICENSE"));
  cpSync(join(goRoot, "PATENTS"), join(staged, "GO-PATENTS"));
  const { archivePath, extracted } = archive(bundle);
  const generated = join(scratch, "go-output");
  run(join(extracted, "buttermilk-go"), [input, generated], { cwd: extracted });
  run("go", ["vet", "./..."], { cwd: generated });
  assert.equal(run("go", ["run", "./tests"], { cwd: generated }), expected);
  ship(archivePath);
}

try {
  mkdirSync(output, { recursive: true });
  if (target === "go") {
    packageGo();
  } else {
    packageTypeScript();
    packageJava();
  }
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
