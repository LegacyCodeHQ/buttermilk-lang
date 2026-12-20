// Drift between the Lean reader and the grammar (notebook: reference/tree-sitter).
// The grammar should read without error exactly the texts that `buttermilk ast`
// reads. Every corpus example, every `.bm` file and `bm` notebook example in the
// repository, and many texts written from the grammar's tokens, go through both.
// The Lean reader is the language, so it is never wrong here: a difference is the
// grammar's to close.
//
// The report has three parts: the inventory, the keywords, punctuation and CST node
// kinds in Lean's source that the grammar lacks or has extra; the texts one reads
// and the other does not; and the shapes, each corpus example whose tree has
// other nodes than Lean's CST of the same text (from `buttermilk-shape`, built
// beside `buttermilk`). Drift is reported, not an error, unless --strict
// is given. A `.bm` file or `bm` example that Lean does not read is always an
// error, since an example must be Buttermilk.
//
// Usage: node conform.mjs [--strict] <path to the buttermilk executable>
// CONFORM_SEED and CONFORM_COUNT change which generated texts are tried.

import { execFile } from "node:child_process";
import { appendFileSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { availableParallelism, tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { promisify } from "node:util";

const run = promisify(execFile);
const here = new URL(".", import.meta.url).pathname;
const strict = process.argv.includes("--strict");
const buttermilk = process.argv.slice(2).find((a) => a !== "--strict");
if (!buttermilk) {
  console.error("usage: node conform.mjs [--strict] <path to the buttermilk executable>");
  process.exit(2);
}

// The constructs the grammar has so far. Each writes a declaration from a source
// of choices, as the grammar at the top of lean/ButtermilkText/Grammar.lean does.
// A construct joins this list when the grammar gains it.
const name = (r) => r.pick(["A", "u8", "Meters", "typed", "x1", "12a", "é", "_", "first", "count", "list"]);
const constructs = [
  // import = "import" name { "." name } "{" name { "," name } "}"
  (r) => ["import", ...sep(r, ".", () => [name(r)]), "{", ...sep(r, ",", () => [name(r)]), "}"],
  // decl = "type" name ":" body;  body = name
  (r) => ["type", name(r), ":", name(r)],
  // body = "list" "<" name ">" [ "+" ]
  (r) => ["type", name(r), ":", "list", "<", name(r), ">", ...(r.int(2) ? ["+"] : [])],
  (r) => ["type", name(r), ":", "range", "<", name(r), ">"],
  (r) => ["let", name(r), ":", name(r), "=", ...value(r, 1), ".", ".", "<", ...value(r, 1)],
  // body = "(" part { "," part } ")";  part = name ":" name
  (r) => ["type", name(r), ":", ...parts(r)],
  // body = choice { "|" choice };  choice = name [ "(" part { "," part } ")" ]
  (r) => ["type", name(r), ":", ...sep(r, "|", () => [name(r), ...(r.int(2) ? parts(r) : [])])],
  // decl = "let" name ":" name "=" value
  (r) => ["let", name(r), ":", name(r), "=", ...value(r, 3)],
  // decl = "op" name ":" granted { "," granted };  granted = opSym | "first" | "count" | "==" | "!="
  (r) => ["op", name(r), ":", ...sep(r, ",", () => r.pick([["+"], ["-"], ["first"], ["count"], ["append"], ...predicateOperators]))],
  // decl = "op" name ":" opSym "(" name "," name ")" "=" value
  (r) => ["op", name(r), ":", opSym(r), "(", name(r), ",", name(r), ")", "=", ...value(r, 3)],
  // decl = [ "entry" ] "fn" name "(" [ param { "," param } ] ")" ":" name [ needs ]
  //        [ "requires" predicate ] [ "ensures" predicate ]
  //        "{" { step } "return" value "}"
  // needs = "needs" "{" name { "," name } "}"
  (r) => [
    ...(r.int(2) ? ["entry"] : []), "fn", ...(r.int(3) ? [] : ["(", name(r), ":", name(r), ")"]),
    name(r), ...sigParams(r), ":", name(r),
    ...(r.int(2) ? ["needs", "{", ...sep(r, ",", () => [name(r)]), "}"] : []),
    ...(r.int(2) ? ["requires", name(r), ...(r.int(3) ? [] : [".", name(r)]), ...comparison(r)] : []),
    ...(r.int(2) ? (r.int(3)
      ? ["ensures", "result", ...comparison(r, true)]
      : ["ensures", "result", ".", name(r), ...comparison(r)]) : []),
    "{", ...Array.from({ length: r.int(4) }, () => step(r)).flat(), "return", ...value(r, 2), "}",
  ],
  (r) => ["let", name(r), ":", name(r), "=", "for", name(r), "in", name(r), "with", name(r), "=",
    ...value(r, 1), "{", ...value(r, 1), "}"],
  // decl = "platform" name "{" { platformItem } "}"
  // platformItem = ( "in" | "out" | "in" "out" ) "type" name ":" body | opSig
  // opSig = "fn" name "(" [ param { "," param } ] ")" ":" name
  (r) => [
    "platform", name(r), "{",
    ...Array.from({ length: r.int(4) }, () =>
      r.int(2)
        ? [...r.pick([["in"], ["out"], ["in", "out"], ["out", "in"], []]), "type", name(r), ":", ...(r.int(2) ? parts(r) : [name(r)])]
        : ["fn", name(r), ...sigParams(r), ":", name(r)],
    ).flat(), "}",
  ],
  // decl = "test" name "{" { line } "}"
  // line = "let" name ":" name "=" value | name "(" [ value { "," value } ] ")"
  //      | name "." name "(" [ value { "," value } ] ")" "returns" value
  (r) => [
    "test", name(r), "{",
    ...Array.from({ length: r.int(4) }, () =>
      [
        () => ["let", name(r), ":", name(r), "=", ...value(r, 2)],
        () => [...opCall(r), "returns", ...value(r, 2)],
        () => [name(r), "(", ...(r.int(4) ? sep(r, ",", () => value(r, 2)) : []), ")"],
      ][r.int(3)](),
    ).flat(), "}",
  ],
];

const predicateOperators = [[">"], ["<"], [">", "="], ["<", "="], ["=", "="], ["!", "="]];

// A signed bound, with either comparison.
function comparison(r, allowParameter = false) {
  const offset = r.int(3) ? [] : [r.pick(["+", "-"]), ...(r.int(2) ? ["-"] : []), "1"];
  const op = r.pick(predicateOperators);
  const bound = allowParameter && offset.length && r.int(2)
    ? [name(r)]
    : [...(r.int(2) ? ["-"] : []), r.pick(["0", "1", "2147483648"])];
  return [...offset, ...op, ...bound];
}

// "(" [ param { "," param } ] ")";  param = name ":" name
function sigParams(r) {
  return ["(", ...(r.int(3) ? sep(r, ",", () => [name(r), ":", name(r)]) : []), ")"];
}

// step = "let" name ":" name "=" value
//      | name "." name "(" [ value { "," value } ] ")"
//      | "let" name ":" name "=" name "." name "(" [ value { "," value } ] ")"
function step(r, depth = 2) {
  const k = r.int(3);
  if (k === 0) return ["let", name(r), ":", name(r), "=", ...value(r, depth)];
  if (k === 1) return ["let", name(r), ":", name(r), "=", ...opCall(r, depth)];
  return opCall(r, depth);
}

// name "." name "(" [ value { "," value } ] ")"
function opCall(r, depth = 2) {
  return [name(r), ".", name(r), "(", ...(r.int(4) ? sep(r, ",", () => value(r, depth)) : []), ")"];
}

// opSym = "+" | "-"
const opSym = (r) => r.pick(["+", "-"]);

// value = term { opSym term }. `depth` bounds how deeply values nest.
function value(r, depth) {
  return sep(r, () => opSym(r), () => term(r, depth));
}

// term = number | text | name "(" field { "," field } ")" | name { "." name }
//      | name "(" [ value { "," value } ] ")" | "(" field { "," field } ")"
//      | "match" name "{" { arm } "}"
// field = name "=" value
function term(r, depth) {
  const fields = () => ["(", ...sep(r, ",", () => [name(r), "=", ...value(r, depth - 1)]), ")"];
  const kind = depth > 0 ? r.int(7) : r.int(3);
  if (kind === 6) return conditional(r, depth - 1);
  if (kind === 5) return ["match", name(r), "{", ...Array.from({ length: r.int(3) }, () => arm(r, depth - 1)).flat(), "}"];
  if (kind === 0) {
    if (!r.int(4)) return [r.pick(['"hi"', '""', '"a \\"b\\" \\\\ \\n\\t"', '"café ☕"', '"\\q"', '"open'])];
    return r.int(3) ? [r.pick(["0", "25", "256", "007"])] : ["-", r.pick(["0", "5", "256"])];
  }
  if (kind === 1) return r.int(5) ? methods(r, depth, [name(r)]) : ["[", ...(r.int(3) ? sep(r, ",", () => value(r, depth - 1)) : []), "]"];
  if (kind === 2) return methods(r, depth, [name(r), ...Array.from({ length: 1 + r.int(2) }, () => [".", name(r)]).flat()]);
  if (kind === 3) return [name(r), ...fields()];
  if (kind === 4 && r.int(2)) {
    const args = r.int(4) ? sep(r, ",", () => value(r, depth - 1)) : [];
    return methods(r, depth, [name(r), "(", ...args, ")"]);
  }
  return fields();
}

// conditional = "if" value predicateOperator value block "else" ( conditional | block )
// block = "{" { step } value "}"
function conditional(r, depth) {
  const block = () => ["{", ...Array.from({ length: r.int(3) }, () => step(r, depth)).flat(), ...value(r, depth), "}"];
  const rest = r.int(3) ? block() : conditional(r, depth);
  return ["if", ...value(r, depth), ...r.pick(predicateOperators), ...value(r, depth), ...block(), "else", ...rest];
}

// arm = name "=>" ( value | "{" { step } value "}" )
function arm(r, depth) {
  const result = r.int(2)
    ? value(r, depth)
    : ["{", ...Array.from({ length: r.int(3) }, () => step(r, depth)).flat(), ...value(r, depth), "}"];
  return [name(r), "=", ">", ...result];
}

// After a name, a path or a call, sometimes calls of a type's functions:
// term "." name "(" [ value { "," value } ] ")"
function methods(r, depth, target) {
  const calls = r.int(3) ? 0 : 1 + r.int(2);
  return [
    ...target,
    ...Array.from({ length: calls }, () => [".", name(r), "(", ...(r.int(3) && depth > 0 ? sep(r, ",", () => value(r, depth - 1)) : []), ")"]).flat(),
  ];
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
const tokens = ["type", "let", "op", "fn", "needs", "return", "entry", "platform", "in", "out", "test", "returns", "import", "requires", "ensures", "match", "if", "else", "when", "and", "or", "promises", "assumes", "unwraps", "!", "result", "list", "first", "count", "_", "A", "u8", "typed", "12", "12a", "é", "a b", ":", "(", ")", ",", "|", "=", "+", "-", ".", "{", "}", "[", "]", "<", ">", '"', '"a"', '"\\"', '"\\\\"'];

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
    for (const seq of level) texts.push(seq.join(" "));
  }
  return texts;
}

// The input of each example in the corpus, as `tree-sitter test` reads it, and
// where it is.
function corpus() {
  const dir = join(here, "test", "corpus");
  const texts = [];
  for (const file of readdirSync(dir).filter((f) => f.endsWith(".txt"))) {
    const content = readFileSync(join(dir, file), "utf8");
    const header = /^={3,}\n([^\n]*)\n(?:[^\n=][^\n]*\n)*={3,}\n/gm;
    const headers = [...content.matchAll(header)];
    const parts = content.split(/^={3,}\n[^\n]*\n(?:[^\n=][^\n]*\n)*={3,}\n/m).slice(1);
    parts.forEach((part, i) => {
      const [input, tree = ""] = part.split(/^-{3,}\n/m);
      texts.push({
        text: input.replace(/^\n/, "").replace(/\n+$/, ""),
        source: `tree-sitter-buttermilk/test/corpus/${file}: ${headers[i][1]}`,
        tree: /^:error$/m.test(headers[i][0]) ? undefined : tree.trim(),
      });
    });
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
    if (file.endsWith(".bm")) texts.push({ text, source: file });
    else {
      for (const m of text.matchAll(/^```bm\n([\s\S]*?)^```$/gm)) {
        const line = text.slice(0, m.index).split("\n").length;
        texts.push({ text: m[1], source: `${file}:${line}` });
      }
    }
  }
  return texts;
}

// A tree's nodes as `buttermilk-shape` prints them: no field names, and no `name`,
// `number` or `text`, which are tokens in Lean's CST, nor a text's escapes.
function nodesOnly(tree) {
  return tree
    .replace(/\w+: /g, "")
    .replace(/\(escape_sequence\)/g, "")
    .replace(/\(text\s*\)/g, "")
    .replace(/\((name|number)\)/g, "")
    .replace(/\s+/g, " ")
    .replace(/ \)/g, ")")
    .trim();
}

// Each corpus example whose tree, as the corpus states it, has other nodes than
// Lean's CST of the same text.
async function shapeDrift(examples, dir) {
  const shape = join(dirname(buttermilk), "buttermilk-shape");
  const lines = [];
  for (const [i, { text, source, tree }] of examples.entries()) {
    const path = join(dir, `shape-${i}.bm`);
    writeFileSync(path, text);
    let lean;
    try {
      lean = (await run(shape, [path])).stdout.trim();
    } catch (e) {
      if (e.code !== 1) throw e;
      continue; // Lean does not read it: that is drift in the texts, not the shape.
    }
    const grammar = nodesOnly(tree);
    if (grammar !== lean) lines.push(`${source}\n    grammar: ${grammar}\n    Lean:    ${lean}`);
  }
  return lines;
}

// What Lean's reader has and the grammar should too: its keywords (isKeyword in
// Grammar.lean), its punctuation (LexKind.of in Lex.lean), and its CST node kinds
// (NodeKind in Cst.lean), each named as the grammar names it.
function leanInventory() {
  const lean = (file) => readFileSync(join(here, "..", "lean", "ButtermilkText", file), "utf8");
  const keywordDef = lean("Grammar.lean").match(/def isKeyword[\s\S]*?\n\n/)?.[0] ?? "";
  const lexDef = lean("Lex.lean").match(/def LexKind\.of[\s\S]*?\n\n/)?.[0] ?? "";
  const nodeDef = lean("Cst.lean").match(/inductive NodeKind where([\s\S]*?)deriving/)?.[1] ?? "";
  return {
    keywords: [...keywordDef.matchAll(/text == "([^"]+)"/g)].map((m) => m[1]),
    punctuation: [...lexDef.matchAll(/c == '(.)'/g)].map((m) => m[1]),
    nodes: [...nodeDef.matchAll(/^\s*\| (\w+)/gm)].map((m) => m[1].replace(/[A-Z]/g, (c) => `_${c.toLowerCase()}`)),
  };
}

// The same, in the generated grammar: its reserved words, the punctuation that
// ends a name, and its named nodes but `name`, `number`, `text` and its escapes, which are tokens in
// Lean's CST, and `never`, a token no text matches.
function grammarInventory() {
  const grammar = JSON.parse(readFileSync(join(here, "src", "grammar.json"), "utf8"));
  const nodes = JSON.parse(readFileSync(join(here, "src", "node-types.json"), "utf8"));
  const notInName = grammar.rules.name.value.match(/^\[\^(.*)\]\+$/)?.[1] ?? "";
  return {
    keywords: grammar.reserved.global.map((r) => r.value),
    punctuation: [...notInName.replace(/\\[trn]|\s/g, "").replace(/\\(.)/g, "$1")],
    nodes: nodes.filter((n) => n.named && !["name", "number", "text", "escape_sequence", "never"].includes(n.type)).map((n) => n.type),
  };
}

// Each difference between two inventories, in words.
function inventoryDrift() {
  const lean = leanInventory();
  const grammar = grammarInventory();
  const lines = [];
  for (const [part, what] of [["keywords", "keyword"], ["punctuation", "punctuation"], ["nodes", "node"]]) {
    for (const x of lean[part].filter((x) => !grammar[part].includes(x))) {
      lines.push(`${what} \`${x}\`: in the Lean reader, not in the grammar`);
    }
    for (const x of grammar[part].filter((x) => !lean[part].includes(x))) {
      lines.push(`${what} \`${x}\`: in the grammar, not in the Lean reader`);
    }
  }
  return lines;
}

// Whether `buttermilk ast` reads each file: `buttermilk-shape --reads` checks many
// files in one process, so the files are split among one process for each core.
async function leanReads(paths, dir) {
  const shape = join(dirname(buttermilk), "buttermilk-shape");
  const n = Math.min(availableParallelism(), paths.length);
  const size = Math.ceil(paths.length / n);
  const parts = await Promise.all(
    Array.from({ length: n }, async (_, k) => {
      const list = join(dir, `reads-${k}.txt`);
      writeFileSync(list, paths.slice(k * size, (k + 1) * size).join("\n"));
      const { stdout } = await run(shape, ["--reads", list], { maxBuffer: 1 << 30 });
      return stdout.split("\n").filter(Boolean).map((line) => line === "1");
    }),
  );
  return parts.flat();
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
const examples = corpus();
const tried = [
  ...examples,
  ...written,
  ...exhaustive().map((text) => ({ text })),
  ...generated(seed, count).map((text) => ({ text })),
];
// Each text once, with the first place it comes from.
const bySource = new Map();
for (const { text, source } of tried) if (!bySource.has(text) || (!bySource.get(text) && source)) bySource.set(text, source);
const texts = [...bySource.keys()];

const dir = mkdtempSync(join(tmpdir(), "buttermilk-conform-"));
try {
  const paths = texts.map((text, i) => {
    const path = join(dir, `${i}.bm`);
    writeFileSync(path, text);
    return path;
  });
  const [lean, tree] = await Promise.all([leanReads(paths, dir), treeSitterReads(paths, dir)]);
  const leanRead = new Map(texts.map((text, i) => [text, lean[i]]));

  // An example Lean does not read is wrong on its own: an error, not drift.
  const notButtermilk = written.filter(({ text }) => !leanRead.get(text));
  for (const { source } of notButtermilk) {
    console.error(`error: ${source}: buttermilk ast does not read this example`);
  }

  const inventory = inventoryDrift();
  const shapes = await shapeDrift(examples.filter((e) => e.tree !== undefined), dir);
  const differ = texts
    .flatMap((text, i) => (lean[i] === tree[i] ? [] : [{ text, lean: lean[i], source: bySource.get(text) }]))
    .sort((a, b) => a.text.length - b.text.length);
  const read = lean.filter(Boolean).length;
  const summary = `${texts.length} texts (${read} read, ${written.length} from the repository, seed ${seed}) and ${examples.filter((e) => e.tree !== undefined).length} corpus trees`;

  // The report, as lines, so it can be printed and, in CI, written to the run's
  // summary.
  const report = [];
  if (inventory.length > 0) {
    report.push("inventory:");
    for (const line of inventory) report.push(`  ${line}`);
  }
  for (const [leanReadsIt, heading] of [
    [true, "buttermilk ast reads, tree-sitter does not"],
    [false, "tree-sitter reads, buttermilk ast does not"],
  ]) {
    const these = differ.filter((d) => d.lean === leanReadsIt);
    if (these.length === 0) continue;
    report.push(`${heading}: ${these.length} texts`);
    for (const d of these.filter((d) => d.source)) report.push(`  ${d.source}`);
    for (const d of these.filter((d) => !d.source).slice(0, 5)) report.push(`  ${JSON.stringify(d.text)}`);
  }
  if (shapes.length > 0) {
    report.push("shapes: corpus trees with other nodes than Lean's CST:");
    for (const line of shapes) report.push(`  ${line}`);
  }

  if (report.length === 0) {
    console.log(`tree-sitter and buttermilk ast agree on ${summary}`);
  } else {
    const say = strict ? console.error : console.log;
    say(`drift between the tree-sitter grammar and buttermilk ast, over ${summary}:`);
    for (const line of report) say(`  ${line}`);
    say(strict ? "Close the gaps above." : "Drift is reported, not an error; `make tree-sitter-strict` fails on it.");
    if (strict) process.exitCode = 1;
  }

  // In GitHub Actions: the report on the run's summary page, and drift as a
  // warning on the run, so it is seen without reading the log.
  if (process.env.GITHUB_STEP_SUMMARY) {
    const heading = report.length === 0 ? "agrees with" : "has drifted from";
    appendFileSync(
      process.env.GITHUB_STEP_SUMMARY,
      `## The tree-sitter grammar ${heading} the Lean reader\n\n${summary}\n\n` +
        (report.length === 0 ? "" : `\`\`\`\n${report.join("\n")}\n\`\`\`\n\nRun \`make tree-sitter-strict\` to close the gaps.\n`),
    );
  }
  if (process.env.GITHUB_ACTIONS && report.length > 0) {
    const gaps = inventory.length > 0
      ? inventory.join("; ")
      : `${differ.length} texts read differently, ${shapes.length} corpus trees shaped differently`;
    console.log(`::warning title=Grammar drift::The tree-sitter grammar has drifted from the Lean reader: ${gaps}`);
  }
  if (notButtermilk.length > 0) process.exitCode = 1;
} finally {
  rmSync(dir, { recursive: true, force: true });
}
