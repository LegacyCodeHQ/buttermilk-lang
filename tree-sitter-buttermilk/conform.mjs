// Same files (notebook: reference/tree-sitter): the grammar reads without error
// exactly the texts that `buttermilk ast` reads. Every corpus example, every `.bm`
// file and `bm` notebook example in the repository, and many texts written from
// the grammar's tokens, go through both; any text that one
// reads and the other does not fails the check. The Lean reader is the language,
// so it is never wrong here: a difference is the grammar's to fix.
//
// Usage: node conform.mjs <path to the buttermilk executable>
// CONFORM_SEED and CONFORM_COUNT change which generated texts are tried.

import { execFile } from "node:child_process";
import { mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { join } from "node:path";
import { promisify } from "node:util";

const run = promisify(execFile);
const here = new URL(".", import.meta.url).pathname;
const buttermilk = process.argv[2];
if (!buttermilk) {
  console.error("usage: node conform.mjs <path to the buttermilk executable>");
  process.exit(2);
}

// The constructs the grammar has so far. Each writes a declaration from a source
// of choices, as the grammar at the top of lean/ButtermilkText/Grammar.lean does.
// A construct joins this list when the grammar gains it.
const name = (r) => r.pick(["A", "u8", "Meters", "typed", "x1", "12a", "é"]);
const constructs = [
  // decl = "type" name ":" body;  body = name
  (r) => ["type", name(r), ":", name(r)],
  // body = "(" part { "," part } ")";  part = name ":" name
  (r) => ["type", name(r), ":", ...parts(r)],
  // body = choice { "|" choice };  choice = name [ "(" part { "," part } ")" ]
  (r) => ["type", name(r), ":", ...sep(r, "|", () => [name(r), ...(r.int(2) ? parts(r) : [])])],
  // decl = "let" name ":" name "=" value
  (r) => ["let", name(r), ":", name(r), "=", ...value(r, 3)],
  // decl = "op" name ":" opSym { "," opSym }
  (r) => ["op", name(r), ":", ...sep(r, ",", () => [opSym(r)])],
  // decl = "op" name ":" opSym "(" name "," name ")" "=" value
  (r) => ["op", name(r), ":", opSym(r), "(", name(r), ",", name(r), ")", "=", ...value(r, 3)],
  // decl = "fn" name "(" ")" ":" name [ needs ] "{" { step } "return" value "}"
  // needs = "needs" "{" name { "," name } "}"
  (r) => [
    "fn", name(r), "(", ")", ":", name(r),
    ...(r.int(2) ? ["needs", "{", ...sep(r, ",", () => [name(r)]), "}"] : []),
    "{", ...Array.from({ length: r.int(4) }, () => step(r)).flat(), "return", ...value(r, 2), "}",
  ],
];

// step = "let" name ":" name "=" value | name "." name "(" value ")"
function step(r) {
  return r.int(2)
    ? ["let", name(r), ":", name(r), "=", ...value(r, 2)]
    : [name(r), ".", name(r), "(", ...value(r, 2), ")"];
}

// opSym = "+" | "-"
const opSym = (r) => r.pick(["+", "-"]);

// value = term { opSym term }. `depth` bounds how deeply values nest.
function value(r, depth) {
  return sep(r, () => opSym(r), () => term(r, depth));
}

// term = number | name "(" field { "," field } ")" | name { "." name }
//      | "(" field { "," field } ")";  field = name "=" value
function term(r, depth) {
  const fields = () => ["(", ...sep(r, ",", () => [name(r), "=", ...value(r, depth - 1)]), ")"];
  const kind = depth > 0 ? r.int(5) : r.int(3);
  if (kind === 0) return [r.pick(["0", "25", "256", "007"])];
  if (kind === 1) return [name(r)];
  if (kind === 2) return [name(r), ...Array.from({ length: 1 + r.int(2) }, () => [".", name(r)]).flat()];
  if (kind === 3) return [name(r), ...fields()];
  return fields();
}

// "(" part { "," part } ")";  part = name ":" name
function parts(r) {
  return ["(", ...sep(r, ",", () => [name(r), ":", name(r)]), ")"];
}

// One to three of something, a mark between each two. `mark` may be a function
// that picks one.
function sep(r, mark, one) {
  const items = Array.from({ length: 1 + r.int(3) }, one);
  const between = typeof mark === "function" ? mark : () => mark;
  return items.flatMap((item, i) => (i === 0 ? item : [between(), ...item]));
}

// Every word and mark the constructs write, and some they never do, for mutations.
const tokens = ["type", "let", "op", "fn", "needs", "return", "A", "u8", "typed", "12", "12a", "é", "a b", ":", "(", ")", ",", "|", "=", "+", "-", ".", "{", "}"];

// What goes between tokens. An empty one joins two words into one.
const gaps = [" ", " ", " ", "\n", "\t", "\r\n", "  ", ""];

// A small seeded random source, so a failure can be run again.
function random(seed) {
  let s = seed >>> 0;
  const next = () => {
    s = (s + 0x6d2b79f5) >>> 0;
    let t = s;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
  const int = (n) => Math.floor(next() * n);
  return { int, pick: (xs) => xs[int(xs.length)] };
}

// Join tokens into text, with a gap between each two.
function write(r, toks) {
  return toks.map((t, i) => (i === 0 ? t : r.pick(gaps) + t)).join("");
}

// Declarations from the constructs, then up to two changes: a token dropped,
// added, or replaced. Most texts that are changed no longer read, which is where
// the two readers are most likely to differ.
function generated(seed, count) {
  const r = random(seed);
  const texts = [];
  for (let i = 0; i < count; i++) {
    let toks = [];
    for (let d = r.int(4); d > 0; d--) toks.push(...r.pick(constructs)(r));
    for (let m = r.int(3); m > 0; m--) {
      const at = r.int(toks.length + 1);
      const change = r.int(3);
      if (change === 0 && toks.length > 0) toks.splice(Math.min(at, toks.length - 1), 1);
      else if (change === 1) toks.splice(at, 0, r.pick(tokens));
      else if (toks.length > 0) toks[Math.min(at, toks.length - 1)] = r.pick(tokens);
    }
    texts.push(write(r, toks) + r.pick(["", "\n"]));
  }
  return texts;
}

// Every sequence of up to three tokens, one space apart.
function exhaustive() {
  let level = [[]];
  const texts = [""];
  for (let n = 1; n <= 3; n++) {
    level = level.flatMap((seq) => tokens.map((t) => [...seq, t]));
    texts.push(...level.map((seq) => seq.join(" ")));
  }
  return texts;
}

// The input of each example in the corpus, as `tree-sitter test` reads it.
function corpus() {
  const dir = join(here, "test", "corpus");
  const texts = [];
  for (const file of readdirSync(dir).filter((f) => f.endsWith(".txt"))) {
    const parts = readFileSync(join(dir, file), "utf8").split(/^={3,}\n[^\n]*\n(?:[^\n=][^\n]*\n)*={3,}\n/m);
    for (const part of parts.slice(1)) {
      texts.push(part.split(/^-{3,}\n/m)[0].replace(/^\n/, "").replace(/\n+$/, ""));
    }
  }
  return texts;
}

// The Buttermilk written elsewhere in the repository: every `.bm` file git tracks,
// and every notebook example marked `bm` (not `bm unread`, which the Lean reader
// does not read yet).
async function repository() {
  const root = join(here, "..");
  const { stdout } = await run("git", ["ls-files", "--", "*.bm", "notebook/*.md"], { cwd: root });
  const texts = [];
  for (const file of stdout.split("\n").filter(Boolean)) {
    const text = readFileSync(join(root, file), "utf8");
    if (file.endsWith(".bm")) texts.push(text);
    else for (const m of text.matchAll(/^```bm\n([\s\S]*?)^```$/gm)) texts.push(m[1]);
  }
  return texts;
}

// Whether `buttermilk ast` reads each file, a few at a time.
async function leanReads(paths) {
  const reads = new Array(paths.length);
  let next = 0;
  const worker = async () => {
    while (next < paths.length) {
      const i = next++;
      try {
        await run(buttermilk, ["ast", paths[i]]);
        reads[i] = true;
      } catch (e) {
        if (e.code !== 1) throw e;
        reads[i] = false;
      }
    }
  };
  await Promise.all(Array.from({ length: availableParallelism() }, worker));
  return reads;
}

// Whether tree-sitter reads each file without an ERROR or MISSING node.
async function treeSitterReads(paths, dir) {
  const list = join(dir, "paths");
  writeFileSync(list, paths.join("\n"));
  let stdout;
  try {
    ({ stdout } = await run("tree-sitter", ["parse", "-q", "-j", "--paths", list, "-p", here, "--config-path", join(here, "config.json")], {
      maxBuffer: 1 << 30,
    }));
  } catch (e) {
    if (e.code !== 1) throw e;
    stdout = e.stdout;
  }
  const summary = JSON.parse(stdout.slice(stdout.indexOf("\n{") + 1));
  const reads = new Map(summary.parse_summaries.map((s) => [s.file, s.successful]));
  return paths.map((p) => reads.get(p));
}

const seed = Number(process.env.CONFORM_SEED ?? 1);
const count = Number(process.env.CONFORM_COUNT ?? 3000);
const written = await repository();
const texts = [...new Set([...corpus(), ...written, ...exhaustive(), ...generated(seed, count)])];

const dir = mkdtempSync(join(tmpdir(), "buttermilk-conform-"));
try {
  const paths = texts.map((text, i) => {
    const path = join(dir, `${i}.bm`);
    writeFileSync(path, text);
    return path;
  });
  const [lean, tree] = await Promise.all([leanReads(paths), treeSitterReads(paths, dir)]);
  const differ = texts.flatMap((text, i) => (lean[i] === tree[i] ? [] : [{ text, lean: lean[i] }]));
  const read = lean.filter(Boolean).length;
  if (differ.length === 0) {
    console.log(
      `tree-sitter and buttermilk ast agree on ${texts.length} texts (${read} read, ${written.length} from the repository, seed ${seed})`,
    );
  } else {
    console.error(`tree-sitter and buttermilk ast disagree on ${differ.length} of ${texts.length} texts (seed ${seed}):`);
    for (const { text, lean } of differ.slice(0, 20)) {
      console.error(`  ${JSON.stringify(text)}: buttermilk ast ${lean ? "reads" : "refuses"} it, tree-sitter does not`);
    }
    process.exitCode = 1;
  }
} finally {
  rmSync(dir, { recursive: true, force: true });
}
