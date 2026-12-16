// buttermilk-ts: the TypeScript target (notebook: targets/typescript).
//
// Reads the IR `buttermilk ir` writes (targets/ir.schema.json) and writes a
// TypeScript module that runs `main`, gives it Node's console, and exits with its
// exit code. Each Buttermilk type keeps its name, every operation is a function,
// and values come in the IR's order, each after what it uses.
//
// Usage: node buttermilk-ts.ts [--test] <file.json>     (or the IR on standard input)
//
// With --test, the console prints each value in the reference's format, for the
// check; without it, as Node's console.log does.

import { readFileSync } from "node:fs";

/** The IR version this target reads. */
const VERSION = "0.0.0";

type At = { line: number; column: number };
type Op = "+" | "-";
type PartType = { name: string; type: string };
type Field = { name: string; value: Expr };
type Expr =
  | { number: number; type: string }
  | { parts: Field[]; type: string }
  | { tag: string; parts: Field[]; type: string }
  | { ref: string; kind: "value" | "local" | "param"; type: string }
  | { part: string; of: Expr; type: string }
  | { call: Op; kind: "primitive" | "defined"; type: string; left: Expr; right: Expr };
type TypeDecl =
  | { name: string; builtin: boolean; at: At | null; stored: string }
  | { name: string; builtin: boolean; at: At | null; parts: PartType[] }
  | { name: string; builtin: boolean; at: At | null; choices: { tag: string; parts: PartType[] }[] };
type Operation =
  | { type: string; op: Op; at: At; primitive: true }
  | { type: string; op: Op; at: At; left: string; right: string; body: Expr };
type Step =
  | { let: string; type: string; at: At; value: Expr }
  | { service: string; operation: string; at: At; argument: Expr };
type Program = {
  version: string;
  source: string;
  types: TypeDecl[];
  operations: Operation[];
  services: { name: string; builtin: boolean; operations: { name: string; takes: string; returns: string }[] }[];
  values: { name: string; type: string; at: At; value: Expr }[];
  main: { at: At; needs: string[]; steps: Step[]; exitCode: Expr } | null;
};

/** Words TypeScript does not take as a name, and names a program needs itself. */
const RESERVED = new Set([
  "break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete",
  "do", "else", "enum", "export", "extends", "false", "finally", "for", "function", "if",
  "import", "in", "instanceof", "new", "null", "return", "super", "switch", "this", "throw",
  "true", "try", "typeof", "var", "void", "while", "with", "yield", "let", "static",
  "implements", "interface", "package", "private", "protected", "public", "await",
  "arguments", "eval", "undefined", "NaN", "Infinity", "console", "globalThis", "process",
]);

/** A name in TypeScript: `_` after a reserved word. Buttermilk names have no `_`. */
const tsName = (name: string): string => (RESERVED.has(name) ? `${name}_` : name);

/** The function for a type's operation: `Meters_plus`. */
const opName = (type: string, op: Op): string => `${type}_${op === "+" ? "plus" : "minus"}`;

/** An object of members: `{ a, b }`, or `{}` with none. */
const object = (members: string[]): string => (members.length === 0 ? "{}" : `{ ${members.join(", ")} }`);

/** A value as a TypeScript expression. */
function expr(e: Expr): string {
  if ("number" in e) return `${e.number} as ${e.type}`;
  if ("tag" in e) return object([`$tag: "${e.tag}"`, ...e.parts.map((f) => `${f.name}: ${expr(f.value)}`)]);
  if ("parts" in e) return object(e.parts.map((f) => `${f.name}: ${expr(f.value)}`));
  if ("ref" in e) return tsName(e.ref);
  if ("part" in e) return `${expr(e.of)}.${e.part}`;
  return `${opName(e.type, e.call)}(${expr(e.left)}, ${expr(e.right)})`;
}

/** A type's parts as object members. */
const members = (parts: PartType[]): string[] => parts.map((p) => `readonly ${p.name}: ${p.type}`);

/** A type declaration. */
function typeDecl(t: TypeDecl): string {
  if ("stored" in t) return `type ${t.name} = number & { readonly __type: "${t.name}" };`;
  if ("parts" in t) return t.parts.length === 0 ? `type ${t.name} = {};` : `type ${t.name} = { ${members(t.parts).join("; ")} };`;
  const choices = t.choices.map((c) => `  | { ${[`readonly $tag: "${c.tag}"`, ...members(c.parts)].join("; ")} }`);
  return `type ${t.name} =\n${choices.join("\n")};`;
}

/** An operation as a function. */
function operation(o: Operation): string {
  const name = opName(o.type, o.op);
  if ("primitive" in o) return `function ${name}(a: ${o.type}, b: ${o.type}): ${o.type} { return (a ${o.op} b) as ${o.type}; }`;
  // `_` is a parameter the result never reads; TypeScript allows each name once.
  const left = o.left === "_" ? "_left" : tsName(o.left);
  const right = o.right === "_" ? "_right" : tsName(o.right);
  return `function ${name}(${left}: ${o.type}, ${right}: ${o.type}): ${o.type} {\n  return ${expr(o.body)};\n}`;
}

/** What a `Console` is. */
const CONSOLE = "type $Console = { readonly print: (value: unknown) => void };";

/** The function that writes a value as Buttermilk does. */
const SHOW = [
  "function $show(v: unknown): string {",
  '  if (typeof v === "number") return String(v);',
  "  const o = v as { readonly [k: string]: unknown };",
  '  const parts = Object.keys(o).filter((k) => k !== "$tag").map((k) => `${k} = ${$show(o[k])}`);',
  '  if ("$tag" in o) return parts.length === 0 ? String(o.$tag) : `${String(o.$tag)}(${parts.join(", ")})`;',
  '  return `(${parts.join(", ")})`;',
  "}",
].join("\n");

/** The line after which normal and test mode differ. */
export const CONSOLE_MARKER = "// The console main is given.";

/**
 * A program that runs `main`. Its console prints each value as Node does,
 * `{ x: 0, y: 0 }`; with `test`, as the reference does, `(x = 0, y = 0)`, so a
 * check can compare the two. Only what follows CONSOLE_MARKER differs.
 */
export function typescript(p: Program, test = false): string {
  if (p.version !== VERSION) {
    throw new Error(`IR version ${JSON.stringify(p.version)} is not one buttermilk-ts reads: it reads ${VERSION}`);
  }
  const main = p.main;
  if (main === null) throw new Error("no `main` to run: add `fn main(): ExitCode { return 0 }`");
  const steps = main.steps.map((s) =>
    "let" in s
      ? `  const ${tsName(s.let)}: ${s.type} = ${expr(s.value)};`
      : `  ${s.service}.${s.operation}(${expr(s.argument)});`,
  );
  const params = main.needs.map((n) => `${n}: $${n}`).join(", ");
  const print = test ? "console.log($show(value))" : "console.log(value)";
  const services = main.needs.map(() => `{ print: (value) => ${print} }`).join(", ");
  const sections = [
    p.types.map(typeDecl),
    [CONSOLE],
    p.operations.map(operation),
    p.values.map((v) => `const ${tsName(v.name)}: ${v.type} = ${expr(v.value)};`),
    [`function $main(${params}): number {\n${[...steps, `  return ${expr(main.exitCode)};`].join("\n")}\n}`],
    [CONSOLE_MARKER],
    test ? [SHOW] : [],
    ["declare const process: { exitCode: number };", `process.exitCode = $main(${services});`],
    ["export {};"],
  ].filter((s) => s.length > 0);
  return `// Generated by buttermilk-ts.\n\n${sections.map((s) => s.join("\n")).join("\n\n")}`;
}

if (import.meta.main) {
  const args = process.argv.slice(2);
  const test = args.includes("--test");
  const path = args.find((a) => a !== "--test");
  try {
    const program = JSON.parse(readFileSync(path ?? 0, "utf8")) as Program;
    process.stdout.write(`${typescript(program, test)}\n`);
  } catch (e) {
    process.stderr.write(`error: ${e instanceof Error ? e.message : String(e)}\n`);
    process.exitCode = 1;
  }
}
