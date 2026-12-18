import { execFileSync } from "node:child_process";
import { cpSync, mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { tmpdir } from "node:os";
import { basename, join, resolve } from "node:path";

const [version, destination] = process.argv.slice(2);
if (!/^\d+\.\d+\.\d+$/.test(version ?? "") || !destination) {
  throw new Error("usage: node scripts/package-cli.mjs <version> <output-directory>");
}

const root = resolve(import.meta.dirname, "..");
const lean = join(root, "lean");
const prefix = process.env.BUTTERMILK_LEAN_PREFIX ??
  execFileSync("lean", ["--print-prefix"], { cwd: lean, encoding: "utf8" }).trim();
const windows = process.platform === "win32";
const executable = windows ? "buttermilk.exe" : "buttermilk";
const tar = windows ? join(process.env.SystemRoot ?? "C:/Windows", "System32", "tar.exe") : "tar";
const bundle = `buttermilk-${version}-${process.platform}-${process.arch}`;
const output = resolve(destination);
mkdirSync(output, { recursive: true });
const archive = join(output, bundle + (windows ? ".zip" : ".tar.gz"));

const scratch = mkdtempSync(join(tmpdir(), "buttermilk-cli-"));
try {
  const packed = join(scratch, basename(archive));
  const staged = join(scratch, "stage", bundle);
  const extracted = join(scratch, "extracted");
  mkdirSync(staged, { recursive: true });
  mkdirSync(extracted);
  cpSync(join(lean, ".lake", "build", "bin", executable), join(staged, executable));
  cpSync(join(root, "std"), join(staged, "std"), { recursive: true });
  cpSync(join(lean, "INSTALL.md"), join(staged, "README.md"));
  cpSync(join(root, "LICENSE"), join(staged, "LICENSE"));
  cpSync(join(prefix, "LICENSE"), join(staged, "LEAN-LICENSE"));
  cpSync(join(prefix, "LICENSES"), join(staged, "LEAN-THIRD-PARTY-LICENSES"));

  execFileSync(tar, [windows ? "-acf" : "-czf", packed, "-C", join(scratch, "stage"), bundle]);
  execFileSync(tar, ["-xf", packed, "-C", extracted]);

  // Check an existing program from outside the repository so it must use the bundled std/.
  const binary = join(extracted, bundle, executable);
  const example = join(scratch, "lists.bm");
  cpSync(join(root, "targets", "conformance", "examples", "lists.bm"), example);
  const env = { ...process.env, BUTTERMILK_TEST_EXECUTABLE: binary };
  delete env.BUTTERMILK_STD;
  execFileSync(binary, ["check", example], { cwd: scratch, env, stdio: "inherit" });
  execFileSync(process.execPath, ["--test", join(root, "editors", "lsp.test.mjs")], {
    cwd: scratch,
    env,
    stdio: "inherit",
    timeout: 60_000,
  });

  const digest = createHash("sha256").update(readFileSync(packed)).digest("hex");
  cpSync(packed, archive);
  writeFileSync(archive + ".sha256", `${digest}  ${basename(archive)}\n`);
  console.log(archive);
} finally {
  rmSync(scratch, { recursive: true, force: true });
}
