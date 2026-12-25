// buttermilk-ts: the TypeScript target (notebook: targets/typescript).
//
// Reads the IR `buttermilk ir` writes (targets/ir.schema.json) and writes a
// program into two folders (notebook: targets, Generated and agent code):
// generated/, a module for each .bm file and index.ts, its entry point, rewritten on every
// run; tests/, a recorder for each contract and a runner for each test,
// rewritten on every run; and agent/, a placeholder for each contract's
// implementation and each entry point's wiring, written only when missing. Each Buttermilk type keeps its
// name, every operation is a function, and values come in the IR's order, each
// after what it uses.
//
// Usage: node buttermilk-ts.ts <file.json> <directory>

import { existsSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { join } from "node:path";

/** The IR version this target reads. */
const VERSION = "0.0.0";

type At = { line: number; column: number };
type Op = "+" | "-" | "/" | "*" | "count" | "first" | "append";
type PartType = { name: string; type: string };
type Field = { name: string; value: Expr };
type Expr =
  | { number: number; type: string }
  | { long: string; type: string }
  | { double: string; type: string }
  | { text: string; type: string }
  | { parts: Field[]; type: string }
  | { tag: string; parts: Field[]; type: string }
  | { ref: string; kind: "value" | "local" | "param"; type: string }
  | { part: string; of: Expr; type: string }
  | { call: Op; kind: "primitive" | "defined"; type: string; left: Expr; right: Expr }
  | { range: string; type: string; start: Expr; end: Expr; at: At }
  | { append: Expr; item: Expr; type: string }
  | { compare: "==" | "!=" | "<" | "<=" | ">" | ">="; type: string; left: Expr; right: Expr }
  | { apply: string; arguments: Expr[]; type: string }
  | { list: Expr[]; type: string }
  | { convert: Expr; type: string };
type Limits = { from: string; until: string };
type TypeDecl = { platform?: string; limits?: Limits } & InFile & (
  | { name: string; builtin: boolean; at: At | null; stored: string }
  | { name: string; builtin: boolean; at: At | null; range: string }
  | { name: string; builtin: boolean; at: At | null; parts: PartType[] }
  | { name: string; builtin: boolean; at: At | null; choices: { tag: string; parts: PartType[] }[] }
  | { name: string; builtin: boolean; at: At | null; list: string; nonEmpty: boolean; set?: true; map?: true });
type Operation = InFile & (
  | { type: string; op: Op; at: At; primitive: true }
  | { type: string; op: Op; at: At; left: string; right: string; body: Expr });
type Step =
  | { let: string; type: string; at: At; value: Expr }
  | { let: string; type: string; at: At; contract: string; operation: string; arguments: Expr[] }
  | { let: string; type: string; at: At; for: Expr; item: string; itemType: string;
      accumulator: string; initial: Expr; steps: Step[]; result: Expr }
  | { let: string; type: string; at: At; match: Expr; arms: { tag: string; steps: Step[]; result: Expr }[] }
  | { contract: string; operation: string; at: At; arguments: Expr[] };
type TestStep =
  | { let: string; type: string; at: At; value: Expr }
  | { contract: string; operation: string; at: At; arguments: Expr[]; returns: Expr };
/** A value a promise reads (notebook: reference/promises). */
export type PromiseTerm =
  | { param: string; parts: string[] }
  | { query: string; arguments: PromiseTerm[] }
  | { tag: string; type: string; parts: { name: string; value: PromiseTerm }[] }
  | { number: string }
  | { text: string };
/** What a promise says. */
export type PromiseCondition =
  | { compare: string; left: PromiseTerm; right: PromiseTerm }
  | { and: [PromiseCondition, PromiseCondition] }
  | { or: [PromiseCondition, PromiseCondition] };
type Contract = InFile & {
  name: string;
  operations: {
    name: string;
    params: { name: string; type: string }[];
    returns: string;
    promises: PromiseCondition[];
    assumes: string[];
  }[];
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
  /** A type's function, named `Money.doubled`, its first parameter the value it is called on. */
  method?: boolean;
  file?: string;
};
/** Where a declaration is: one of the program's files, `""` for a built-in. */
type InFile = { file?: string };
type Program = {
  version: string;
  source: string;
  files?: { name: string }[];
  types: TypeDecl[];
  operations: Operation[];
  contracts: Contract[];
  values: ({ name: string; type: string; at: At; value: Expr } & InFile)[];
  functions: Fn[];
  tests?: { name: string; at: At; steps: TestStep[]; call: Expr }[];
};

/** Words TypeScript does not take as a name, and names a program needs itself. */
const RESERVED = new Set([
  "break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete",
  "do", "else", "enum", "export", "extends", "false", "finally", "for", "function", "if",
  "import", "in", "instanceof", "new", "null", "return", "super", "switch", "this", "throw",
  "true", "try", "typeof", "var", "void", "while", "with", "yield", "let", "static",
  "implements", "interface", "package", "private", "protected", "public", "await",
  "arguments", "eval", "undefined", "NaN", "Infinity", "console", "globalThis", "process",
  // tests/run.ts imports generated/ under this name, and gives each test its answers.
  "generated", "answers",
]);

/** Names generated/ takes for itself: `show`, and each operation's function, `plusMeters`. */
let taken = new Set<string>();

/** A name in TypeScript: `_` after a reserved word, or one the program takes. Buttermilk names have no `_`. */
/** A type's function, `Money.doubled`, as a function of its type's companion object,
 * `Money.doubled`: the type is plain data, so the function takes the value first. */
const methodName = (name: string): string => {
  const dot = name.indexOf(".");
  return `${ty(name.slice(0, dot))}.${name.slice(dot + 1)}`;
};
const tsName = (name: string): string =>
  name.includes(".") ? methodName(name) : RESERVED.has(name) || taken.has(name) ? `${name}_` : name;

/** Names of the implementations the program imports, `ConsoleImpl`, which no type takes. */
let impls = new Set<string>();

/** A type's or contract's name: `_` after one named like an implementation. */
const ty = (name: string): string =>
  name === "int" ? "number" : name === "long" ? "bigint"
    : impls.has(name) || name === "BoundaryError" ? `${name}_` : name;

/** Whether a type is a primitive itself, as inside a conversion (notebook: reference/conversions). */
const isPrimitive = (name: string): boolean => name === "int" || name === "long";

/**
 * Arithmetic on a primitive itself, inside a conversion: as an operation of a type
 * stored as it, `Math.imul` for an `int` product and 64-bit wrapping for a `long`.
 */
function primitiveArithmetic(type: string, op: Op, left: string, right: string): string {
  if (type === "long") return `BigInt.asIntN(64, (${left}) ${op} (${right}))`;
  if (op === "*") return `Math.imul(${left}, ${right})`;
  if (op === "/") {
    return `((a: number, b: number): number => { if (b === 0) throw new RangeError("division by zero"); ` +
      `return Math.trunc(a / b) | 0; })(${left}, ${right})`;
  }
  return `((${left}) ${op} (${right}))`;
}

/** A contract's implementation, which an agent writes: `ConsoleImpl`. */
const implName = (contract: string): string => `${ty(contract)}Impl`;

/** A contract's implementation's file: `Console` is `console-impl.ts`. */
export const implFile = (contract: string): string =>
  `${contract.replace(/([a-z0-9])([A-Z])/g, "$1-$2").toLowerCase()}-impl.ts`;

/** What a name from generated/ starts with: nothing inside it, `generated.` in tests/. */
let qual = "";

/** The function for a type's operation: `plusMeters`. */
const opWords: Record<Op, string> = {
  "+": "plus", "-": "minus", "/": "divide", "*": "times", count: "count", first: "first", append: "append",
};
const opName = (type: string, op: Op): string => `${opWords[op]}${ty(type)}`;
const isArithmetic = (op: Op): boolean => op === "+" || op === "-" || op === "/" || op === "*";

/** The program's types, by name, and those whose values hold a value of a type with a range. */
let typesByName = new Map<string, TypeDecl>();
let guardedTypes = new Set<string>();

/** Find the types whose values hold, at any depth, a value of a type with a range. */
function findGuarded(p: Program): Set<string> {
  const byName = new Map(p.types.map((t) => [t.name, t] as const));
  const inside = (t: TypeDecl): string[] =>
    "parts" in t ? t.parts.map((q) => q.type)
    : "choices" in t ? t.choices.flatMap((c) => c.parts.map((q) => q.type))
    : "list" in t ? [t.list]
    : "range" in t ? [t.range]
    : [];
  const guarded = new Set(p.types.filter((t) => t.limits !== undefined || ("list" in t && (t.set || t.map))).map((t) => t.name));
  for (let changed = true; changed;) {
    changed = false;
    for (const t of p.types) {
      if (!guarded.has(t.name) && inside(t).some((n) => guarded.has(n) && byName.has(n))) {
        guarded.add(t.name);
        changed = true;
      }
    }
  }
  return guarded;
}

/** The function that checks a value of a type at the boundary: `$checkMinute`. Buttermilk names have no `$`. */
const checkName = (type: string): string => `$check${type}`;

/** Thrown where a value the platform hands in breaks its type's range. */
const BOUNDARY = [
  "/** A value the platform handed in is outside its type's range: `where` says where it came in. */",
  "export class BoundaryError extends Error {",
  "  constructor(message: string) {",
  "    super(message);",
  '    this.name = "BoundaryError";',
  "  }",
  "}",
].join("\n");

/** A guarded type's check: each value with a range inside it, by the path it is at. */
function checkDecl(t: TypeDecl): string {
  const name = ty(t.name);
  const sub = (type: string, value: string, where: string): string[] =>
    guardedTypes.has(type) ? [`${checkName(type)}(${value}, ${where});`] : [];
  let body: string[];
  if ("stored" in t && t.limits !== undefined) {
    const lit = (n: string) => (t.stored === "long" ? `${n}n` : n);
    body = [`if (v < ${lit(t.limits.from)} || v >= ${lit(t.limits.until)}) ` +
      `throw new BoundaryError(\`\${where}: \${v} is outside ${t.name}'s range ${t.limits.from}..<${t.limits.until}\`);`];
  } else if ("parts" in t) {
    body = t.parts.flatMap((q) => sub(q.type, `v.${q.name}`, `\`\${where}.${q.name}\``));
  } else if ("choices" in t) {
    const arms = t.choices.flatMap((c) => {
      const checks = c.parts.flatMap((q) => sub(q.type, `v.${q.name}`, `\`\${where}.${q.name}\``));
      return checks.length === 0 ? [] : [`  case ${JSON.stringify(c.tag)}: {`, ...checks.map((l) => `    ${l}`), "    break;", "  }"];
    });
    body = arms.length === 0 ? [] : ["switch (v.$tag) {", ...arms, "}"];
  } else if ("list" in t) {
    body = [];
    if (t.map) {
      body.push('if (new globalThis.Set(v.map(entry => entry.key)).size !== v.length) throw new BoundaryError(where + ": duplicate map key");');
    }
    if (t.set) {
      if (t.nonEmpty) body.push('if (v.length === 0) throw new BoundaryError(where + ": expected a nonempty set");');
      body.push('if (new globalThis.Set(v).size !== v.length) throw new BoundaryError(where + ": duplicate set member");');
    }
    if (t.limits !== undefined) {
      const { from, until } = t.limits;
      body.push(`if (BigInt(v.length) < ${from}n || BigInt(v.length) >= ${until}n) ` +
        `throw new BoundaryError(\`\${where}: length \${v.length} is outside ${t.name}'s range ${from}..<${until}\`);`);
    }
    if (guardedTypes.has(t.list)) {
      body.push(`v.forEach((item, i) => ${checkName(t.list)}(item, \`\${where}[\${i}]\`));`);
    }
  } else if ("range" in t) {
    body = [...sub(t.range, "v.start", `\`\${where}.start\``), ...sub(t.range, "v.end", `\`\${where}.end\``)];
  } else body = [];
  return `export function ${checkName(t.name)}(v: ${name}, where: string): void {\n${body.map((l) => `  ${l}`).join("\n")}\n}`;
}

/** The program's list types, by name, each with its item type. */
let lists = new Map<string, string>();
let longTypes = new Set<string>();

/** Set what the program names itself, for the program `p`. */
function takeNames(p: Program): void {
  longTypes = new Set(p.types.filter((t) => "stored" in t && t.stored === "long").map((t) => t.name));
  lists = new Map(p.types.flatMap((t) => ("list" in t ? [[t.name, t.list] as [string, string]] : [])));
  impls = new Set(p.contracts.map((c) => `${c.name}Impl`));
  typesByName = new Map(p.types.map((t) => [t.name, t] as const));
  guardedTypes = findGuarded(p);
  taken = new Set(["show", ...p.operations.map((o) => opName(o.type, o.op))]);
}

/** An object of members: `{ a, b }`, or `{}` with none. */
const object = (members: string[]): string => (members.length === 0 ? "{}" : `{ ${members.join(", ")} }`);

/** A value as a TypeScript expression. */
function expr(e: Expr, matched: ReadonlyMap<string, string> = new Map()): string {
  const render = (value: Expr) => expr(value, matched);
  if ("number" in e) return isPrimitive(e.type) ? `${e.number}` : `${e.number} as ${qual}${ty(e.type)}`;
  if ("double" in e) {
    const view = new DataView(new ArrayBuffer(8));
    view.setBigUint64(0, BigInt(e.double));
    const value = view.getFloat64(0);
    return (Object.is(value, -0) ? "-0" : String(value)) + " as " + qual + ty(e.type);
  }
  if ("long" in e) return isPrimitive(e.type) ? `${BigInt(e.long)}n` : `${BigInt(e.long)}n as ${qual}${ty(e.type)}`;
  // A named type stored as a number is that number: it is read as the primitive,
  // then given the conversion's type.
  if ("convert" in e) {
    const item = lists.get(e.type);
    if (item !== undefined) {
      return `(${render(e.convert)} as readonly ${qual}${ty(item)}[] as ${qual}${ty(e.type)})`;
    }
    const primitive = longTypes.has(e.type) ? "bigint" : "number";
    const value = isPrimitive(e.convert.type) ? render(e.convert) : `${render(e.convert)} as ${primitive}`;
    return `(${value} as ${qual}${ty(e.type)})`;
  }
  if ("text" in e) return `${JSON.stringify(e.text)} as ${qual}${ty(e.type)}`;
  if ("tag" in e) return object([`$tag: "${e.tag}"`, ...e.parts.map((f) => `${f.name}: ${render(f.value)}`)]);
  if ("parts" in e) return object(e.parts.map((f) => `${f.name}: ${render(f.value)}`));
  if ("ref" in e) return matched.get(`${e.kind}:${e.ref}`) ??
    (e.kind === "value" ? `${qual}${tsName(e.ref)}` : tsName(e.ref));
  if ("part" in e) {
    if (e.part === "#list length") {
      const length = `${render(e.of)}.length`;
      return `(${longTypes.has(e.type) ? `BigInt(${length})` : length} as ${qual}${ty(e.type)})`;
    }
    if (lists.has(e.of.type) && e.part === "first") return `${render(e.of)}[0]!`;
    return `${render(e.of)}.${e.part}`;
  }
  if ("list" in e) {
    return `[${e.list.map(render).join(", ")}] as readonly ${qual}${ty(lists.get(e.type) ?? "")}[] as ${qual}${ty(e.type)}`;
  }
  if ("apply" in e) return `${qual}${tsName(e.apply)}(${e.arguments.map(render).join(", ")})`;
  if ("append" in e) {
    const item = `${qual}${ty(lists.get(e.type) ?? "")}`;
    return `[...${render(e.append)}, ${render(e.item)}] as readonly ${item}[] as ${qual}${ty(e.type)}`;
  }
  if ("range" in e) {
    const item = `${qual}${ty(e.start.type)}`;
    return `((start: ${item}, end: ${item}) => {
      if (start > end) throw new globalThis.RangeError(\`line ${e.at.line}, column ${e.at.column}: cannot create range: start \${start} is greater than end \${end}\`);
      return { start, end };
    })(${render(e.start)}, ${render(e.end)})`;
  }
  if ("compare" in e) {
    const operator = e.compare === "==" ? "===" : e.compare === "!=" ? "!==" : e.compare;
    const compared = typesByName.get(e.left.type);
    if (lists.has(e.left.type)) {
      return `((${render(e.left)}).length === 0 && (${render(e.right)}).length === 0 ? { $tag: "holds" } : { $tag: "fails" })`;
    }
    if (compared && "choices" in compared) {
      // An object is equal only to itself, so the tags are compared: one side is always a
      // choice without parts. As strings, since TypeScript may already know a side's tag.
      return `(((${render(e.left)}).$tag as string) ${operator} ((${render(e.right)}).$tag as string) ? { $tag: "holds" } : { $tag: "fails" })`;
    }
    return `((${render(e.left)}) ${operator} (${render(e.right)}) ? { $tag: "holds" } : { $tag: "fails" })`;
  }
  if (isPrimitive(e.type)) return primitiveArithmetic(e.type, e.call, render(e.left), render(e.right));
  return `${qual}${opName(e.type, e.call)}(${render(e.left)}, ${render(e.right)})`;
}

/** A type's parts as object members. */
const members = (parts: PartType[]): string[] => parts.map((p) => `readonly ${p.name}: ${ty(p.type)}`);

/** A type declaration, exported so an implementation can name it. */
function typeDecl(t: TypeDecl): string {
  const name = ty(t.name);
  if ("stored" in t) {
    const base = t.stored === "string" ? "string" : t.stored === "long" ? "bigint" : "number";
    return `export type ${name} = ${base} & { readonly __type: "${t.name}" };`;
  }
  if ("range" in t) return `export type ${name} = { readonly start: ${ty(t.range)}; readonly end: ${ty(t.range)} };`;
  if ("parts" in t) return t.parts.length === 0 ? `export type ${name} = {};` : `export type ${name} = { ${members(t.parts).join("; ")} };`;
  if ("list" in t) return `export type ${name} = readonly ${ty(t.list)}[] & { readonly __type: "${t.name}" };`;
  const choices = t.choices.map((c) => `  | { ${[`readonly $tag: "${c.tag}"`, ...members(c.parts)].join("; ")} }`);
  return `export type ${name} =\n${choices.join("\n")};`;
}

/** What an operation returns: `void` for `unit`, or a declared type. */
const returned = (type: string): string => (type === "unit" ? "void" : ty(type));

/** A value a promise reads, as Buttermilk writes it. */
export function termText(t: PromiseTerm): string {
  if ("param" in t) return [t.param, ...t.parts].join(".");
  if ("query" in t) return `${t.query}(${t.arguments.map(termText).join(", ")})`;
  if ("tag" in t) return t.parts.length === 0 ? t.tag : `${t.tag}(${t.parts.map((p) => `${p.name} = ${termText(p.value)}`).join(", ")})`;
  if ("number" in t) return t.number;
  return JSON.stringify(t.text);
}

/** What a promise says, as Buttermilk writes it. */
export function promiseText(c: PromiseCondition): string {
  if ("compare" in c) return `${termText(c.left)} ${c.compare} ${termText(c.right)}`;
  if ("and" in c) return `${promiseText(c.and[0])} and ${promiseText(c.and[1])}`;
  return `${promiseText(c.or[0])} or ${promiseText(c.or[1])}`;
}

/** What an operation promises and assumes, as a doc comment for its implementation. */
function promisesComment(o: Contract["operations"][number], indent: string): string {
  if (o.promises.length === 0 && o.assumes.length === 0) return "";
  const lines = [
    ...o.promises.map((p) => `Promises: once it has run, ${promiseText(p)}. Its tests check this.`),
    ...o.assumes.map((a) => `Assumes: ${a}. Nothing can check this; a reviewer reads the implementation for it.`),
  ];
  return `${indent}/**\n${lines.map((l) => `${indent} * ${l}`).join("\n")}\n${indent} */\n`;
}

/** A contract as an interface, exported for its implementation: `any` is `unknown`. */
function contract(c: Contract): string {
  const ops = c.operations.map((o) => promisesComment(o, "  ") +
    `  ${o.name}(${o.params.map((p) => `${tsName(p.name)}: ${p.type === "any" ? "unknown" : ty(p.type)}`).join(", ")}): ${returned(o.returns)};`);
  return `export interface ${ty(c.name)} {\n${ops.join("\n")}\n}`;
}

/** How long a sequence of earlier calls the promises' tests try, and how many trials each promise gets at most. */
const PROMISE_DEPTH = 2;
const PROMISE_TRIALS = 20000;

/**
 * Sample values of a type, as TypeScript expressions: each choice, a few of each
 * other type; a promise's tests try every operation with every combination.
 */
function samples(p: Program, type: string, depth = 0): string[] {
  const t = p.types.find((d) => d.name === type);
  const cast = (e: string) => `(${e} as generated.${ty(type)})`;
  if (depth > 3) return [];
  const combos = (parts: PartType[]): string[][] => parts.reduce<string[][]>((acc, part) => {
    const values = samples(p, part.type, depth + 1).slice(0, 2);
    return acc.flatMap((a) => values.map((v) => [...a, `${tsName(part.name)}: ${v}`])).slice(0, 4);
  }, [[]]);
  if (t === undefined) {
    if (type === "string") return ['"a"', '"b"'];
    if (type === "int") return ["0", "1"];
    if (type === "long") return ["0n", "1n"];
    return [];
  }
  if ("choices" in t) return t.choices.flatMap((c) =>
    combos(c.parts).map((fields) => cast(`{ $tag: "${c.tag}"${fields.map((f) => `, ${f}`).join("")} }`)));
  if ("parts" in t) return combos(t.parts).map((fields) => cast(`{ ${fields.join(", ")} }`));
  if ("list" in t) return [...(t.nonEmpty ? [] : [cast("[]")]), ...samples(p, t.list, depth + 1).slice(0, 1).map((v) => cast(`[${v}]`))];
  if ("stored" in t) {
    if (t.limits !== undefined) {
      const from = BigInt(t.limits.from);
      const values = [from, ...(BigInt(t.limits.until) > from + 1n ? [from + 1n] : [])];
      return values.map((v) => cast(t.stored === "long" ? `${v}n` : `${v}`));
    }
    return samples(p, t.stored, depth + 1).map(cast);
  }
  return [];
}

/** Every combination of sample arguments for an operation's parameters, at most eight. */
function argumentSets(p: Program, params: { name: string; type: string }[]): string[][] {
  return params.reduce<string[][]>((acc, q) => {
    const values = q.type === "any" ? ["0"] : samples(p, q.type);
    return acc.flatMap((a) => values.map((v) => [...a, v])).slice(0, 8);
  }, [[]]);
}

/** A term of a promise as TypeScript, reading the operation's arguments and asking the implementation's queries. */
function termCode(t: PromiseTerm): string {
  if ("param" in t) return [tsName(t.param), ...t.parts.map(tsName)].join(".");
  if ("query" in t) return `ask(seen, "${t.query}", [${t.arguments.map(termCode).join(", ")}], () => impl.${t.query}(${t.arguments.map(termCode).join(", ")}))`;
  if ("tag" in t) return `({ $tag: "${t.tag}"${t.parts.map((q) => `, ${tsName(q.name)}: ${termCode(q.value)}`).join("")} } as generated.${ty(t.type)})`;
  if ("number" in t) return t.number;
  return JSON.stringify(t.text);
}

/** A promise as a TypeScript condition. */
function conditionCode(c: PromiseCondition): string {
  if ("and" in c) return `(${conditionCode(c.and[0])} && ${conditionCode(c.and[1])})`;
  if ("or" in c) return `(${conditionCode(c.or[0])} || ${conditionCode(c.or[1])})`;
  const l = termCode(c.left), r = termCode(c.right);
  if (c.compare === "==") return `same(${l}, ${r})`;
  if (c.compare === "!=") return `!same(${l}, ${r})`;
  return `(Number(${l}) ${c.compare} Number(${r}))`;
}

/**
 * tests/promises.ts: each promise of each platform's operation, checked against the
 * agent's implementation (notebook: reference/promises). For each promise it tries
 * every sequence of earlier calls to the platform, shortest first, then the operation
 * with each sample of its arguments, and reads the promise through the queries. The
 * first sequence that breaks it is the shortest: it is reported, blaming the
 * implementation, and the run exits with 1. Undefined when nothing promises anything.
 */
export function promiseRunner(p: Program): string | undefined {
  takeNames(p);
  const contracts = p.contracts.filter((c) => c.operations.some((o) => o.promises.length > 0));
  if (contracts.length === 0) return undefined;
  const blocks = contracts.map((c) => {
    const impl = implName(c.name);
    const steps = c.operations.flatMap((o) => argumentSets(p, o.params).map((args) =>
      `  { text: \`${o.name}(${args.map((a) => `\${generated.show(${a})}`).join(", ")})\`, ` +
      `run: (impl) => { ${args.map((a, i) => `const a${i} = ${a}; `).join("")}impl.${o.name}(${args.map((_, i) => `a${i}`).join(", ")}); } },`));
    const promises = c.operations.flatMap((o) => o.promises.map((promise) => {
      const targets = argumentSets(p, o.params).map((args) =>
        `      { text: \`${o.name}(${args.map((_, i) => `\${generated.show(${args[i]})}`).join(", ")})\`, ` +
        `run: (impl) => impl.${o.name}(${args.join(", ")}), ` +
        `holds: (impl, seen) => { ${o.params.map((q, i) => `const ${tsName(q.name)} = ${args[i]}; `).join("")}return ${conditionCode(promise)}; } },`);
      return `  {\n    operation: "${o.name}",\n    promise: ${JSON.stringify(promiseText(promise))},\n    targets: [\n${targets.join("\n")}\n    ],\n  },`;
    }));
    return `check("${c.name}", "agent/${implFile(c.name)}", "${impl}", () => new ${impl}(), [\n${steps.join("\n")}\n], [\n${promises.join("\n")}\n]);`;
  });
  return `// Generated by buttermilk-ts from ${p.source}. Rewritten on every run: do not edit.
// Checks what each platform's operation promises against the agent's implementation
// (notebook: reference/promises). It runs the implementation itself.

import * as generated from "../generated/index.ts";
${contracts.map((c) => `import { ${implName(c.name)} } from "../agent/${implFile(c.name)}";`).join("\n")}

declare const process: { exitCode: number };

type Step<I> = { text: string; run: (impl: I) => void };
type Target<I> = { text: string; run: (impl: I) => void; holds: (impl: I, seen: string[]) => boolean };
type Promised<I> = { operation: string; promise: string; targets: Target<I>[] };

const same = (a: unknown, b: unknown): boolean => generated.show(a) === generated.show(b);

/** Asks a query, noting what it answered. */
function ask<T>(seen: string[], query: string, args: unknown[], answer: () => T): T {
  const value = answer();
  seen.push(\`\${query}(\${args.map((a) => generated.show(a)).join(", ")}) -> \${generated.show(value)}\`);
  return value;
}

/** Every sequence of steps of each length up to \`depth\`, shortest first. */
function* sequences<T>(steps: T[], depth: number): Generator<T[]> {
  let level: T[][] = [[]];
  for (let length = 0; length <= depth; length++) {
    for (const sequence of level) yield sequence;
    level = level.flatMap((sequence) => steps.map((step) => [...sequence, step]));
  }
}

let broken = 0;
let checked = 0;

function check<I>(platform: string, file: string, impl: string, make: () => I, steps: Step<I>[], promises: Promised<I>[]): void {
  for (const promised of promises) {
    let trials = 0;
    search: for (const before of sequences(steps, ${PROMISE_DEPTH})) {
      for (const target of promised.targets) {
        if (trials++ >= ${PROMISE_TRIALS}) break search;
        const seen: string[] = [];
        let failure: string | undefined;
        try {
          const instance = make();
          for (const step of before) step.run(instance);
          target.run(instance);
          if (!target.holds(instance, seen)) failure = "it does not hold";
        } catch (e) {
          failure = \`the implementation threw: \${e instanceof Error ? e.message : String(e)}\`;
        }
        if (failure !== undefined) {
          broken++;
          const calls = [...before.map((s) => s.text), target.text];
          console.log([
            \`PromiseBroken: \${platform}.\${promised.operation} broke its promise\`,
            \`  promise: once it has run, \${promised.promise}\`,
            \`  blaming: the implementation, \${file} (\${impl}.\${promised.operation})\`,
            "  calls:",
            ...calls.map((c, i) => \`    \${i + 1}. \${c}\`),
            ...(seen.length > 0 ? ["  then:", ...seen.map((s) => \`    \${s}\`)] : []),
            \`  so: \${failure}\`,
            "  (assuming the promise is right; if it cannot be kept, tell whoever wrote it)",
          ].join("\\n"));
          break search;
        }
      }
    }
    checked++;
  }
}

${blocks.join("\n\n")}

if (broken > 0) process.exitCode = 1;
else console.log(\`every promise holds: \${checked} checked\`);
`;
}

/**
 * review.md: each operation's assumptions, which nothing can check, with the file and
 * method of the agent's implementation a reviewer reads for each; nothing when no
 * operation assumes anything.
 */
export function reviewFile(p: Program): string | undefined {
  takeNames(p);
  const items = p.contracts.flatMap((c) => c.operations.flatMap((o) => o.assumes.map((a) =>
    `## ${c.name}.${o.name}\n\n- read: \`agent/${implFile(c.name)}\`, method \`${o.name}\` of \`${implName(c.name)}\`\n` +
    `- check that it holds: ${a}\n`)));
  if (items.length === 0) return undefined;
  return `# Review\n\nWritten by buttermilk-ts from ${p.source} on every run. Each item is an assumption of a ` +
    `platform's operation that nothing can check: read the implementation it names and confirm it holds. ` +
    `Everything else is checked by the verifier, the promises' tests or the tests' snapshots.\n\n${items.join("\n")}`;
}

/** An operation as a function. */
function operation(o: Operation): string {
  const name = opName(o.type, o.op);
  const t = ty(o.type);
  if ("primitive" in o) {
    const wide = longTypes.has(o.type);
    const zeroCheck = o.op === "/" && !wide ? 'if (b === 0) throw new RangeError("division by zero"); ' : "";
    const arithmetic = wide ? `BigInt.asIntN(64, a ${o.op} b)`
      : o.op === "/" ? "(Math.trunc(a / b) | 0)" : o.op === "*" ? "Math.imul(a, b)" : `(a ${o.op} b)`;
    return `export function ${name}(a: ${t}, b: ${t}): ${t} { ${zeroCheck}return ${arithmetic} as ${t}; }`;
  }
  // `_` is a parameter the result never reads; TypeScript allows each name once.
  const left = o.left === "_" ? "_left" : tsName(o.left);
  const right = o.right === "_" ? "_right" : tsName(o.right);
  return `export function ${name}(${left}: ${t}, ${right}: ${t}): ${t} {\n  return ${expr(o.body)};\n}`;
}

/** An IR step, with a separate block for each selected arm. */
function stepLines(step: Step, indent: string, matched: ReadonlyMap<string, string> = new Map()): string[] {
  const render = (value: Expr) => expr(value, matched);
  if ("value" in step) {
    return [`${indent}const ${tsName(step.let)}: ${ty(step.type)} = ${render(step.value)};`];
  }
  if ("for" in step) {
    const binding = tsName(step.let);
    const collection = `_collection_${binding}`;
    const state = `_state_${binding}`;
    const cursor = `_cursor_${binding}`;
    const item = tsName(step.item);
    const isList = lists.has(step.for.type);
    const iteration = isList
      ? `for (const ${item} of ${collection}) {`
      : `for (let ${cursor} = ${collection}.start; ${cursor} < ${collection}.end; ${cursor}++) {`;
    return [
      `${indent}const ${binding}: ${ty(step.type)} = ((): ${ty(step.type)} => {`,
      `${indent}  const ${collection} = ${render(step.for)};`,
      `${indent}  let ${state}: ${ty(step.type)} = ${render(step.initial)};`,
      `${indent}  ${iteration}`,
      ...(!isList ? [`${indent}    const ${item} = ${cursor};`] : []),
      `${indent}    const ${tsName(step.accumulator)} = ${state};`,
      ...step.steps.flatMap((inner) => stepLines(inner, indent + "    ", matched)),
      `${indent}    ${state} = ${render(step.result)};`,
      `${indent}  }`,
      `${indent}  return ${state};`,
      `${indent}})();`,
    ];
  }
  if ("match" in step) {
    const armIndent = indent + "    ";
    const subject = `_subject_${tsName(step.let)}`;
    const armMatches = new Map(matched);
    if ("ref" in step.match) armMatches.set(`${step.match.kind}:${step.match.ref}`, subject);
    return [
      `${indent}const ${tsName(step.let)}: ${ty(step.type)} = ((): ${ty(step.type)} => {`,
      // Each match tests the declared union, even inside an arm of an earlier match.
      `${indent}  const ${subject} = (${render(step.match)}) as ${ty(step.match.type)};`,
      `${indent}  switch (${subject}.$tag) {`,
      ...step.arms.flatMap((arm) => [
        `${armIndent}case ${JSON.stringify(arm.tag)}: {`,
        ...arm.steps.flatMap((inner) => stepLines(inner, armIndent + "  ", armMatches)),
        `${armIndent}  return ${expr(arm.result, armMatches)};`,
        `${armIndent}}`,
      ]),
      `${indent}  }`,
      `${indent}  throw new Error("No arm for the matched tag");`,
      `${indent}})();`,
    ];
  }
  const call = `${ty(step.contract)}.${step.operation}(${step.arguments.map(render).join(", ")})`;
  if (!("let" in step) || step.let === "_") return [`${indent}${call};`];
  // An answer the platform hands back is checked where it comes in.
  const answer = guardedTypes.has(step.type)
    ? [`${indent}${checkName(step.type)}(${tsName(step.let)}, ${JSON.stringify(`${step.contract}.${step.operation}`)});`]
    : [];
  return [`${indent}const ${tsName(step.let)}: ${ty(step.type)} = ${call};`, ...answer];
}

/** A function that is no entry point: its values, then what it returns. */
function fn(f: Fn): string {
  const params = f.params.map((p) => `${tsName(p.name)}: ${ty(p.type)}`).join(", ");
  const steps = f.steps.flatMap((s) => stepLines(s, "  "));
  return `export function ${tsName(f.name)}(${params}): ${ty(f.result)} {\n${[...steps, `  return ${expr(f.returnValue)};`].join("\n")}\n}`;
}

/**
 * A type's companion object, named as the type is: its functions, each taking the
 * value it belongs to first, `Money.doubled(price)`. TypeScript keeps a type's name
 * and a value's apart, so both are `Money`.
 */
function companion(type: string, methods: Fn[]): string {
  const members = methods.map((f) => {
    const params = f.params.map((q) => `${tsName(q.name)}: ${ty(q.type)}`).join(", ");
    const steps = f.steps.flatMap((s) => stepLines(s, "    "));
    return `  ${f.name.slice(f.name.indexOf(".") + 1)}(${params}): ${ty(f.result)} {\n` +
      `${[...steps, `    return ${expr(f.returnValue)};`].join("\n")}\n  },`;
  });
  return `export const ${ty(type)} = {\n${members.join("\n")}\n};`;
}

/** `show`, which writes a value as Buttermilk does: an implementation may use it. */
const SHOW = [
  "export function show(v: unknown): string {",
  '  if (typeof v === "number" || typeof v === "bigint") return String(v);',
  '  if (Array.isArray(v)) return `[${v.map((x) => show(x)).join(", ")}]`;',
  String.raw`  if (typeof v === "string") return '"' + v.replaceAll("\\", "\\\\").replaceAll('"', '\\"').replaceAll("\n", "\\n").replaceAll("\t", "\\t") + '"';`,
  "  const o = v as { readonly [k: string]: unknown };",
  '  const parts = Object.keys(o).filter((k) => k !== "$tag").map((k) => `${k} = ${show(o[k])}`);',
  '  if ("$tag" in o) return parts.length === 0 ? String(o.$tag) : `${String(o.$tag)}(${parts.join(", ")})`;',
  '  return `(${parts.join(", ")})`;',
  "}",
].join("\n");

/** An entry point: its contracts, then its parameters; its steps, then what it returns. */
function entry(f: Fn): string {
  const params = [...f.needs.map((n) => `${ty(n)}: ${ty(n)}`), ...f.params.map((p) => `${tsName(p.name)}: ${ty(p.type)}`)];
  // What the platform hands in is checked before anything else runs.
  const checks = f.params.filter((p) => guardedTypes.has(p.type))
    .map((p) => `  ${checkName(p.type)}(${tsName(p.name)}, ${JSON.stringify(`${f.name}: ${p.name}`)});`);
  const steps = [...checks, ...f.steps.flatMap((s) => stepLines(s, "  "))];
  return `export function ${tsName(f.name)}(${params.join(", ")}): ${ty(f.result)} {\n${[...steps, `  return ${expr(f.returnValue)};`].join("\n")}\n}`;
}

/** Everything written in Buttermilk, in one module that imports nothing. */
export function typescript(p: Program): string {
  if (p.version !== VERSION) {
    throw new Error(`IR version ${JSON.stringify(p.version)} is not one buttermilk-ts reads: it reads ${VERSION}`);
  }
  takeNames(p);
  const sections = [
    p.types.map(typeDecl),
    ...(guardedTypes.size > 0 ? [[BOUNDARY], p.types.filter((t) => guardedTypes.has(t.name)).map(checkDecl)] : []),
    p.contracts.map(contract),
    p.operations.filter((o) => isArithmetic(o.op)).map(operation),
    p.functions.filter((f) => !f.entry && !f.method).map(fn),
    p.types.filter((t) => p.functions.some((f) => f.method && f.name.startsWith(`${t.name}.`)))
      .map((t) => companion(t.name, p.functions.filter((f) => f.method && f.name.startsWith(`${t.name}.`)))),
    p.values.map((v) => `export const ${tsName(v.name)}: ${ty(v.type)} = ${expr(v.value)};`),
    p.functions.filter((f) => f.entry).map(entry),
    [SHOW],
  ].filter((s) => s.length > 0);
  return `// Generated by buttermilk-ts from ${p.source}. Rewritten on every run: do not edit.\n\n` +
    `${sections.map((s) => s.join("\n")).join("\n\n")}`;
}

/** What a file of the program declares, as TypeScript sections in order. */
function sections(p: Program, inFile: (file: string) => boolean): string[][] {
  const at = (d: InFile): boolean => inFile(d.file ?? "");
  const methodsOf = (t: string): Fn[] => p.functions.filter((f) => f.method && f.name.startsWith(`${t}.`));
  return [
    p.types.filter(at).map(typeDecl),
    p.types.filter((t) => at(t) && guardedTypes.has(t.name)).map(checkDecl),
    p.contracts.filter(at).map(contract),
    p.operations.filter((o) => at(o) && (isArithmetic(o.op))).map(operation),
    p.functions.filter((f) => at(f) && !f.entry && !f.method).map(fn),
    p.types.filter((t) => at(t) && methodsOf(t.name).length > 0).map((t) => companion(t.name, methodsOf(t.name))),
    p.values.filter(at).map((v) => `export const ${tsName(v.name)}: ${ty(v.type)} = ${expr(v.value)};`),
    p.functions.filter((f) => at(f) && f.entry).map(entry),
  ].filter((s) => s.length > 0);
}

/** What a file of the program exports, as an import names it: a type with no
 * companion and a contract as types only. */
function exportsOf(p: Program, file: string): string[] {
  const at = (d: InFile): boolean => (d.file ?? "") === file;
  const hasCompanion = (t: string): boolean => p.functions.some((f) => f.method && f.name.startsWith(`${t}.`));
  return [
    ...p.types.filter(at).map((t) => (hasCompanion(t.name) ? ty(t.name) : `type ${ty(t.name)}`)),
    ...p.types.filter((t) => at(t) && guardedTypes.has(t.name)).map((t) => checkName(t.name)),
    ...(file === "" && guardedTypes.size > 0 ? ["BoundaryError"] : []),
    ...p.contracts.filter(at).map((c) => `type ${ty(c.name)}`),
    ...p.operations.filter((o) => at(o) && (isArithmetic(o.op))).map((o) => opName(o.type, o.op)),
    ...p.functions.filter((f) => at(f) && !f.method).map((f) => tsName(f.name)),
    ...p.values.filter(at).map((v) => tsName(v.name)),
  ];
}

/** A file's module in generated/: `shop.bm` is `shop.ts`, `std.lists` is `std_lists.ts`. */
const moduleName = (file: string): string => `${file === "" ? "builtin" : file.replaceAll(".", "_")}.ts`;

/** A closure's type can mention a caller's captured types. A method can also
 * call a dispatcher generated in the root module. Collect just these forward
 * references to preserve the order of ordinary top-level value evaluation. */
function typedCallReferences(value: unknown, names: Set<string>): void {
  if (value === null || typeof value !== "object") return;
  for (const [key, member] of Object.entries(value)) {
    if ((key === "apply" || key === "type" || key === "result") && typeof member === "string") names.add(member);
    else typedCallReferences(member, names);
  }
}

function generatedForwardImports(p: Program, file: string, later: string[]): string[] {
  const referenced = new Set<string>();
  const types = p.types.filter((t) => (t.file ?? "") === file);
  const receiverTypes = new Set(types.map((t) => t.name));
  typedCallReferences(types, referenced);
  for (const f of p.functions) {
    if (f.method ? receiverTypes.has(f.params[0]?.type) : (f.file ?? "") === file) {
      typedCallReferences(f, referenced);
    }
  }
  return later.flatMap((module) => {
    const referencedHere = (d: InFile & { name: string }): boolean =>
      d.file === module && referenced.has(d.name);
    const exported = [
      ...p.types.filter(referencedHere).map((t) => `type ${ty(t.name)}`),
      ...p.functions.filter((f) => f.at.line === 0 && referencedHere(f)).map((f) => tsName(f.name)),
    ];
    return exported.length === 0 ? [] : [`import { ${exported.join(", ")} } from "./${moduleName(module)}";`];
  });
}

/**
 * generated/: one module for each of the program's files, each importing what the
 * files before it export, then builtin.ts, with the built-in types and `show`, and
 * index.ts, which exports them all: generated/'s entry point, for tests/ and agent/.
 */
export function typescriptFiles(p: Program): Map<string, string> {
  if (p.files === undefined || p.files.length === 0) return new Map([["index.ts", typescript(p)]]);
  if (p.version !== VERSION) {
    throw new Error(`IR version ${JSON.stringify(p.version)} is not one buttermilk-ts reads: it reads ${VERSION}`);
  }
  takeNames(p);
  const files = new Map<string, string>();
  const names = ["", ...p.files.map((f) => f.name)];
  const hasGeneratedDeclarations = p.functions.some((f) => f.at.line === 0)
    || p.types.some((t) => t.at?.line === 0);
  names.forEach((name, k) => {
    const imports = names.slice(0, k).flatMap((before) => {
      const exported = exportsOf(p, before);
      return exported.length === 0 ? [] : [`import { ${exported.join(", ")} } from "./${moduleName(before)}";`];
    });
    if (hasGeneratedDeclarations) {
      imports.push(...generatedForwardImports(p, name, names.slice(k + 1)));
    }
    const body = [...(name === "" && guardedTypes.size > 0 ? [[BOUNDARY]] : []),
      ...sections(p, (file) => file === name), ...(name === "" ? [[SHOW]] : [])];
    const from = name === "" ? p.source : `${name.replaceAll(".", "/")}.bm`;
    files.set(moduleName(name), `// Generated by buttermilk-ts from ${from}. Rewritten on every run: do not edit.\n\n` +
      (imports.length > 0 ? `${imports.join("\n")}\n\n` : "") + `${body.map((s) => s.join("\n")).join("\n\n")}\n`);
  });
  // Dispatchers introduce imports back to the root. Enter the module graph
  // at the root so imported values initialize before the root reads them.
  const exportedModules = hasGeneratedDeclarations ? [...names.slice(-1), ...names.slice(0, -1)] : names;
  files.set("index.ts", `// Generated by buttermilk-ts from ${p.source}. Rewritten on every run: do not edit.\n` +
    `// Everything the program's files declare, for tests/ and agent/ to import.\n\n` +
    exportedModules.map((name) => `export * from "./${moduleName(name)}";`).join("\n") + "\n");
  return files;
}

/**
 * tests/run.ts: a recorder for each contract, then a runner that runs each test,
 * printing what the reference prints (notebook:
 * reference/tests). It names what generated/ declares as `generated.Meters`, and
 * each test's values are in a method of their own, so no name of the runner meets
 * one of the program's.
 */
// Numeric brands disappear at runtime. Keep type information for nested values.
function traceSupport(p: Program): string {
  const types = Object.fromEntries(p.types.map((t) => [t.name, t]));
  return `type Field = { name: string; type: string };
type Shape = { stored?: string; list?: string; parts?: Field[]; choices?: { tag: string; parts: Field[] }[] };
const shapes = ${JSON.stringify(types)} as unknown as Record<string, Shape>;
function trace(value: unknown, type: string, key = false): string {
  const shape = shapes[type];
  if (shape?.stored === "double") {
    const view = new DataView(new ArrayBuffer(8));
    view.setFloat64(0, key && value === 0 ? 0 : value as number);
    return "double(" + JSON.stringify(String(view.getBigUint64(0))) + ")";
  }
  if (shape?.list) return "[" + (value as unknown[]).map(v => trace(v, shape.list!, key)).join(", ") + "]";
  const obj = value as Record<string, unknown>;
  const fields = shape?.parts ?? shape?.choices?.find(c => c.tag === obj.$tag)?.parts;
  if (!fields?.length) return generated.show(value);
  return String(obj.$tag ?? "") + "(" + fields.map(f => f.name + " = " + trace(obj[f.name], f.type, key)).join(", ") + ")";
}`;
}

export function testRunner(p: Program): string {
  takeNames(p);
  qual = "generated.";
  const g = (name: string): string => `generated.${ty(name)}`;
  const recorder = (c: Contract): string => {
    const ops = c.operations.map((o) => {
      const params = o.params.map((q) => `${tsName(q.name)}: ${q.type === "any" ? "unknown" : g(q.type)}`);
      const render = (key: boolean) => o.params.map((q) => `\${trace(${tsName(q.name)}, ${JSON.stringify(q.type)}, ${key})}`).join(", ");
      const call = `const call = \`${c.name}.${o.name}(${render(false)})\`;\n    console.log(\`  \${call}\`);`;
      if (o.returns === "unit") return `  ${o.name}(${params.join(", ")}): void {\n    ${call}\n  }`;
      return `  ${o.name}(${params.join(", ")}): ${g(o.returns)} {\n    ${call}\n` +
        `    const key = \`${c.name}.${o.name}(${render(true)})\`;\n    if (!this.answers.has(key)) throw new Error(\`\${call} has no answer\`);\n` +
        `    return this.answers.get(key) as ${g(o.returns)};\n  }`;
    });
    return `class ${c.name}Recorder implements ${g(c.name)} {\n` +
      `  readonly answers: Map<string, unknown>;\n\n` +
      `  constructor(answers: Map<string, unknown>) {\n    this.answers = answers;\n  }\n\n${ops.join("\n")}\n}`;
  };
  const given = (needs: string[], answers: string): string[] => needs.map((n) => `new ${n}Recorder(${answers})`);
  const methods: string[] = [];
  const runs: string[] = [];
  for (const t of p.tests ?? []) {
    if (!("apply" in t.call)) continue;
    const call = t.call;
    const f = p.functions.find((fn) => fn.name === call.apply);
    if (f === undefined) continue;
    const types = f.params.map((q) => g(q.type));
    const lines = t.steps.map((st) =>
      "value" in st
        ? `    const ${tsName(st.let)}: ${g(st.type)} = ${expr(st.value)};`
        : `    answers.set(\`${st.contract}.${st.operation}(${st.arguments.map((a) => `\${trace(${expr(a)}, ${JSON.stringify(a.type)}, true)}`).join(", ")})\`, ` +
          `${expr(st.returns)});`);
    methods.push([
      `  ${JSON.stringify(t.name)}(answers: Map<string, unknown>): [${types.join(", ")}] {`,
      ...lines,
      `    return [${call.arguments.map((argument) => expr(argument)).join(", ")}];`,
      "  },",
    ].join("\n"));
    const params = f.params.map((q, i) => `${tsName(q.name)}: ${types[i]}`);
    runs.push(`record(${JSON.stringify(t.name)}, ${JSON.stringify(call.apply)}, ${JSON.stringify(f.params.map(q => q.type))}, ${JSON.stringify(f.result)}, tests[${JSON.stringify(t.name)}], ` +
      `(${["answers: Map<string, unknown>", ...params].join(", ")}) => ` +
      `generated.${tsName(call.apply)}(${[...given(f.needs, "answers"), ...f.params.map((q) => tsName(q.name))].join(", ")}));`);
  }
  qual = "";
  return [
    `// Generated by buttermilk-ts from ${p.source}. Rewritten on every run: do not edit.`,
    "// Runs each test, recording each call to a contract (notebook: reference/tests).",
    "",
    'import * as generated from "../generated/index.ts";',
    "",
    traceSupport(p),
    ...p.contracts.map((c) => `${recorder(c)}\n`),
    "/** Each test's values for its entry point; it gives the answers its calls need. */",
    `const tests = {\n${methods.join("\n")}\n};`,
    "",
    "/** Runs a test's entry point with its values, recording the call, each call to a contract, and what it returns. */",
    "function record<A extends unknown[]>(test: string, entry: string, types: string[], resultType: string, given: (answers: Map<string, unknown>) => A,",
    "    run: (answers: Map<string, unknown>, ...values: A) => unknown): void {",
    "  const answers = new Map<string, unknown>();",
    "  const values = given(answers);",
    "  console.log(`test ${test}`);",
    '  console.log(`  ${entry}(${values.map((v, i) => trace(v, types[i])).join(", ")})`);',
    "  const result = run(answers, ...values);",
    "  console.log(`  returns ${trace(result, resultType)}`);",
    "}",
    "",
    ...runs,
    "",
  ].join("\n");
}

/** The header of a file in agent/: who wrote it, who owns it now, and what to write. */
const owned = (p: Program, what: string): string =>
  `// Written by buttermilk-ts from ${p.source}, once: yours from now on.\n// ${what}\n`;

/**
 * agent/main.ts: the program's start, filled in. It calls `main` with each
 * contract's implementation and the process's arguments, and exits with what it
 * returns; the agent writes only the two conversions, from the arguments to
 * `main`'s parameter and from its exit code to the process's.
 */
function mainFile(p: Program, f: Fn): string {
  const param = f.params[0];
  const types = [...(param === undefined ? [] : [param.type]), f.result];
  const conversions = [
    ...(param === undefined ? [] : [`export function to${param.type}(incoming: readonly string[]): ${ty(param.type)} {\n` +
      `  throw new Error("to${param.type} is not written yet");\n}`]),
    `export function from${f.result}(${tsName(f.result.charAt(0).toLowerCase() + f.result.slice(1))}: ${ty(f.result)}): number {\n` +
      `  throw new Error("from${f.result} is not written yet");\n}`,
  ];
  const given = [...f.needs.map((n) => `new ${implName(n)}()`),
    ...(param === undefined ? [] : [`to${param.type}(process.argv.slice(2))`])];
  return owned(p, `It starts the program: \`main\` (${p.source}, line ${f.at.line}) gets each contract's implementation ` +
      `and the process's arguments, and its exit code is the process's. Write the conversions.`) +
    `import { ${[tsName(f.name), ...[...new Set(types)].map((t) => `type ${ty(t)}`)].join(", ")} } from "../generated/index.ts";\n` +
    f.needs.map((n) => `import { ${implName(n)} } from "./${implFile(n)}";\n`).join("") +
    `\ndeclare const process: { argv: string[]; exitCode: number };\n\n` +
    `${conversions.join("\n\n")}\n\n` +
    `process.exitCode = from${f.result}(${tsName(f.name)}(${given.join(", ")}));\n`;
}

/** agent/: each file's name and its first text, a placeholder where the agent writes. */
export function agentFiles(p: Program): Map<string, string> {
  takeNames(p);
  const files = new Map<string, string>();
  for (const c of p.contracts) {
    const types = new Set(c.operations.flatMap((o) => [...o.params.map((q) => q.type), o.returns])
      .filter((t) => t !== "any" && t !== "unit").map(ty));
    const ops = c.operations.map((o) =>
      `  ${o.name}(${o.params.map((q) => `${tsName(q.name)}: ${q.type === "any" ? "unknown" : ty(q.type)}`).join(", ")}): ${returned(o.returns)} {\n` +
      `    throw new Error("${c.name}.${o.name} is not written yet");\n  }`);
    const bound = c.operations.some((o) => o.promises.length > 0 || o.assumes.length > 0)
      ? " Keep what each operation promises and assumes: its interface says what." : "";
    files.set(implFile(c.name), owned(p, `Implement the contract \`${c.name}\`: Buttermilk calls it, and you decide what it does.${bound}`) +
      `import type { ${[ty(c.name), ...types].join(", ")} } from "../generated/index.ts";\n\n` +
      `export class ${implName(c.name)} implements ${ty(c.name)} {\n${ops.join("\n\n")}\n}\n`);
  }
  const platform = (name: string) => p.types.find((t) => t.name === name)?.platform;
  for (const f of p.functions.filter((f) => f.entry)) {
    if (f.name === "main") {
      files.set("main.ts", mainFile(p, f));
      continue;
    }
    const ins = f.params.filter((q) => platform(q.type) === "in" || platform(q.type) === "in out").map((q) => q.type);
    const out = platform(f.result) === "out" || platform(f.result) === "in out" ? [f.result] : [];
    const conversions = [
      ...ins.map((t) => `export function to${t}(incoming: unknown): ${ty(t)} {\n  throw new Error("to${t} is not written yet");\n}`),
      ...out.map((t) => `export function from${t}(${tsName(t.charAt(0).toLowerCase() + t.slice(1))}: ${ty(t)}): unknown {\n` +
        `  throw new Error("from${t} is not written yet");\n}`),
    ];
    files.set(`${f.name}.ts`, owned(p, `Call \`${f.name}\` (${p.source}, line ${f.at.line}) from your platform: turn what comes in into ` +
        `its parameters, and what it returns into what goes out.`) +
      `import { ${[tsName(f.name), ...[...new Set([...ins, ...out])].map((t) => `type ${ty(t)}`)].join(", ")} } from "../generated/index.ts";\n` +
      (conversions.length > 0 ? `\n${conversions.join("\n\n")}\n` : ""));
  }
  return files;
}

if (import.meta.main) {
  const [path, dir] = process.argv.slice(2);
  try {
    if (path === undefined || dir === undefined) throw new Error("usage: buttermilk-ts <file.json> <directory>");
    const program = JSON.parse(readFileSync(path, "utf8")) as Program;
    const generated = typescriptFiles(program);
    rmSync(join(dir, "generated"), { recursive: true, force: true });
    mkdirSync(join(dir, "generated"), { recursive: true });
    for (const [name, text] of generated) writeFileSync(join(dir, "generated", name), text.endsWith("\n") ? text : `${text}\n`);
    rmSync(join(dir, "tests"), { recursive: true, force: true });
    mkdirSync(join(dir, "tests"), { recursive: true });
    writeFileSync(join(dir, "tests", "run.ts"), testRunner(program));
    const promises = promiseRunner(program);
    if (promises !== undefined) writeFileSync(join(dir, "tests", "promises.ts"), promises);
    mkdirSync(join(dir, "agent"), { recursive: true });
    for (const [name, text] of agentFiles(program)) {
      const file = join(dir, "agent", name);
      if (!existsSync(file)) writeFileSync(file, text);
    }
    const review = reviewFile(program);
    if (review === undefined) rmSync(join(dir, "review.md"), { force: true });
    else writeFileSync(join(dir, "review.md"), review);
  } catch (e) {
    process.stderr.write(`error: ${e instanceof Error ? e.message : String(e)}\n`);
    process.exitCode = 1;
  }
}
