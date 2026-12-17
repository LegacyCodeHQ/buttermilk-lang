// buttermilk-ts: the TypeScript target (notebook: targets/typescript).
//
// Reads the IR `buttermilk ir` writes (targets/ir.schema.json) and writes
// buttermilk.ts, a module that runs `main`, gives it each contract's
// implementation, ConsoleImpl from console-impl.ts, and exits with its exit code.
// An agent writes each implementation in a file of its own, which the generator
// never touches (notebook: reference/contracts). Each Buttermilk type keeps its
// name, every operation is a function, and values come in the IR's order, each
// after what it uses.
//
// Usage: node buttermilk-ts.ts <file.json>     (or the IR on standard input)

import { readFileSync } from "node:fs";

/** The IR version this target reads. */
const VERSION = "0.0.0";

type At = { line: number; column: number };
type Op = "+" | "-";
type PartType = { name: string; type: string };
type Field = { name: string; value: Expr };
type Expr =
  | { number: number; type: string }
  | { text: string; type: string }
  | { parts: Field[]; type: string }
  | { tag: string; parts: Field[]; type: string }
  | { ref: string; kind: "value" | "local" | "param"; type: string }
  | { part: string; of: Expr; type: string }
  | { call: Op; kind: "primitive" | "defined"; type: string; left: Expr; right: Expr }
  | { apply: string; arguments: Expr[]; type: string };
type TypeDecl = { platform?: string } & (
  | { name: string; builtin: boolean; at: At | null; stored: string }
  | { name: string; builtin: boolean; at: At | null; parts: PartType[] }
  | { name: string; builtin: boolean; at: At | null; choices: { tag: string; parts: PartType[] }[] });
type Operation =
  | { type: string; op: Op; at: At; primitive: true }
  | { type: string; op: Op; at: At; left: string; right: string; body: Expr };
type Step =
  | { let: string; type: string; at: At; value: Expr }
  | { contract: string; operation: string; at: At; arguments: Expr[] };
type Contract = {
  name: string;
  operations: { name: string; params: { name: string; type: string }[]; returns: string }[];
};
type Fn = {
  name: string;
  entry: boolean;
  at: At;
  params: PartType[];
  result: string;
  needs: string[];
  steps: Step[];
  returnValue: Expr;
};
type Program = {
  version: string;
  source: string;
  types: TypeDecl[];
  operations: Operation[];
  contracts: Contract[];
  values: { name: string; type: string; at: At; value: Expr }[];
  functions: Fn[];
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

/** Names of the implementations the program imports, `ConsoleImpl`, which no type takes. */
let impls = new Set<string>();

/** A type's or contract's name: `_` after one named like an implementation. */
const ty = (name: string): string => (impls.has(name) ? `${name}_` : name);

/** A contract's implementation, which an agent writes: `ConsoleImpl`. */
const implName = (contract: string): string => `${ty(contract)}Impl`;

/** A contract's implementation's file: `Console` is `console-impl.ts`. */
export const implFile = (contract: string): string =>
  `${contract.replace(/([a-z0-9])([A-Z])/g, "$1-$2").toLowerCase()}-impl.ts`;

/** The function for a type's operation: `Meters_plus`. */
const opName = (type: string, op: Op): string => `${ty(type)}_${op === "+" ? "plus" : "minus"}`;

/** An object of members: `{ a, b }`, or `{}` with none. */
const object = (members: string[]): string => (members.length === 0 ? "{}" : `{ ${members.join(", ")} }`);

/** A value as a TypeScript expression. */
function expr(e: Expr): string {
  if ("number" in e) return `${e.number} as ${ty(e.type)}`;
  if ("text" in e) return `${JSON.stringify(e.text)} as ${ty(e.type)}`;
  if ("tag" in e) return object([`$tag: "${e.tag}"`, ...e.parts.map((f) => `${f.name}: ${expr(f.value)}`)]);
  if ("parts" in e) return object(e.parts.map((f) => `${f.name}: ${expr(f.value)}`));
  if ("ref" in e) return tsName(e.ref);
  if ("part" in e) return `${expr(e.of)}.${e.part}`;
  if ("apply" in e) return `${tsName(e.apply)}(${e.arguments.map(expr).join(", ")})`;
  return `${opName(e.type, e.call)}(${expr(e.left)}, ${expr(e.right)})`;
}

/** A type's parts as object members. */
const members = (parts: PartType[]): string[] => parts.map((p) => `readonly ${p.name}: ${ty(p.type)}`);

/** A type declaration, exported so an implementation can name it. */
function typeDecl(t: TypeDecl): string {
  const name = ty(t.name);
  if ("stored" in t) {
    const base = t.stored === "string" ? "string" : "number";
    return `export type ${name} = ${base} & { readonly __type: "${t.name}" };`;
  }
  if ("parts" in t) return t.parts.length === 0 ? `export type ${name} = {};` : `export type ${name} = { ${members(t.parts).join("; ")} };`;
  const choices = t.choices.map((c) => `  | { ${[`readonly $tag: "${c.tag}"`, ...members(c.parts)].join("; ")} }`);
  return `export type ${name} =\n${choices.join("\n")};`;
}

/** A contract as an interface, exported for its implementation: `any` is `unknown`. */
function contract(c: Contract): string {
  const ops = c.operations.map((o) =>
    `  ${o.name}(${o.params.map((p) => `${tsName(p.name)}: ${p.type === "any" ? "unknown" : ty(p.type)}`).join(", ")}): void;`);
  return `export interface ${ty(c.name)} {\n${ops.join("\n")}\n}`;
}

/** An operation as a function. */
function operation(o: Operation): string {
  const name = opName(o.type, o.op);
  const t = ty(o.type);
  if ("primitive" in o) return `function ${name}(a: ${t}, b: ${t}): ${t} { return (a ${o.op} b) as ${t}; }`;
  // `_` is a parameter the result never reads; TypeScript allows each name once.
  const left = o.left === "_" ? "_left" : tsName(o.left);
  const right = o.right === "_" ? "_right" : tsName(o.right);
  return `function ${name}(${left}: ${t}, ${right}: ${t}): ${t} {\n  return ${expr(o.body)};\n}`;
}

/** A function that is no entry point: its values, then what it returns. */
function fn(f: Fn): string {
  const params = f.params.map((p) => `${tsName(p.name)}: ${ty(p.type)}`).join(", ");
  const steps = f.steps.map((s) => ("let" in s ? `  const ${tsName(s.let)}: ${ty(s.type)} = ${expr(s.value)};` : ""));
  return `function ${tsName(f.name)}(${params}): ${ty(f.result)} {\n${[...steps, `  return ${expr(f.returnValue)};`].join("\n")}\n}`;
}

/** `$show`, which writes a value as Buttermilk does: an implementation may use it. */
const SHOW = [
  "export function $show(v: unknown): string {",
  '  if (typeof v === "number") return String(v);',
  String.raw`  if (typeof v === "string") return '"' + v.replaceAll("\\", "\\\\").replaceAll('"', '\\"').replaceAll("\n", "\\n").replaceAll("\t", "\\t") + '"';`,
  "  const o = v as { readonly [k: string]: unknown };",
  '  const parts = Object.keys(o).filter((k) => k !== "$tag").map((k) => `${k} = ${$show(o[k])}`);',
  '  if ("$tag" in o) return parts.length === 0 ? String(o.$tag) : `${String(o.$tag)}(${parts.join(", ")})`;',
  '  return `(${parts.join(", ")})`;',
  "}",
].join("\n");

/**
 * buttermilk.ts: a module that runs `main`, giving it each contract's
 * implementation, `ConsoleImpl`, imported from `console-impl.ts`.
 */
export function typescript(p: Program): string {
  if (p.version !== VERSION) {
    throw new Error(`IR version ${JSON.stringify(p.version)} is not one buttermilk-ts reads: it reads ${VERSION}`);
  }
  const main = p.main;
  if (main === null) throw new Error("no `main` to run: add `entry fn main(): ExitCode { return 0 }`");
  const platform = p.types.find((t) => t.platform !== undefined);
  if (platform !== undefined) {
    throw new Error(`\`${platform.name}\` is a platform type, which buttermilk-ts does not write yet`);
  }
  const other = p.functions.find((f) => f.entry && f.name !== "main");
  if (other !== undefined) {
    throw new Error(`\`${other.name}\` is an entry point other than \`main\`, which buttermilk-ts does not write yet`);
  }
  impls = new Set(p.contracts.map((c) => `${c.name}Impl`));
  const steps = main.steps.map((s) =>
    "let" in s
      ? `  const ${tsName(s.let)}: ${ty(s.type)} = ${expr(s.value)};`
      : `  ${ty(s.contract)}.${s.operation}(${s.arguments.map(expr).join(", ")});`,
  );
  const params = main.needs.map((n) => `${ty(n)}: ${ty(n)}`).join(", ");
  const given = main.needs.map((n) => `new ${implName(n)}()`).join(", ");
  const sections = [
    main.needs.map((n) => `import { ${implName(n)} } from "./${implFile(n)}";`),
    p.types.map(typeDecl),
    p.contracts.map(contract),
    p.operations.map(operation),
    p.functions.filter((f) => !f.entry).map(fn),
    p.values.map((v) => `const ${tsName(v.name)}: ${ty(v.type)} = ${expr(v.value)};`),
    [`function $main(${params}): number {\n${[...steps, `  return ${expr(main.exitCode)};`].join("\n")}\n}`],
    [SHOW],
    ["declare const process: { exitCode: number };", `process.exitCode = $main(${given});`],
  ].filter((s) => s.length > 0);
  return `// Generated by buttermilk-ts from ${p.source}.\n\n${sections.map((s) => s.join("\n")).join("\n\n")}`;
}

if (import.meta.main) {
  const path = process.argv[2];
  try {
    const program = JSON.parse(readFileSync(path ?? 0, "utf8")) as Program;
    process.stdout.write(`${typescript(program)}\n`);
  } catch (e) {
    process.stderr.write(`error: ${e instanceof Error ? e.message : String(e)}\n`);
    process.exitCode = 1;
  }
}
