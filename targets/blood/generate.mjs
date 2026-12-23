// Consume only checked Buttermilk IR. The Lean reader and checker own the language.
import { readFileSync } from "node:fs";
import { pathToFileURL } from "node:url";

function unsupported(detail) {
  throw new Error(`Blood target does not support ${detail}`);
}

function name(id) {
  if (!/^[A-Za-z][A-Za-z0-9_]*$/.test(id)) unsupported(`identifier ${id}`);
  return "bm_" + id;
}

export function generate(ir) {
  if (ir.version !== "0.0.0") unsupported(`IR version ${ir.version}`);
  if (ir.files.length !== 1) unsupported("multiple files");
  for (const key of ["values", "contracts"]) {
    if (ir[key]?.length) unsupported(key);
  }

  const types = new Map();
  const declarations = ir.types.map(t => {
    if (t.stored !== "int" || t.limits || t.platform) unsupported(`type ${t.name}`);
    name(t.name);
    const id = "Bm" + t.name;
    types.set(t.name, id);
    return `@derive(Copy)
pub struct ${id} {
    pub value: i32,
}`;
  });

  function type(id) {
    return types.get(id) ?? unsupported(`type ${id}`);
  }

  function subtract(id) {
    return "bmop_subtract_" + type(id);
  }

  for (const op of ir.operations) {
    if (!op.primitive || op.op !== "-") unsupported(`operation ${op.op}`);
    const item = type(op.type);
    declarations.push(`@overflow(wrap)
priv fn ${subtract(op.type)}(left: ${item}, right: ${item}) -> ${item} {
    ${item} { value: left.value - right.value }
}`);
  }

  function expression(e) {
    if (Number.isInteger(e.number)) return `${type(e.type)} { value: ${e.number} }`;
    if (e.kind === "param" || e.kind === "local") return name(e.ref);
    if (e.kind === "primitive" && e.call === "-") {
      return `${subtract(e.type)}(${expression(e.left)}, ${expression(e.right)})`;
    }
    if (e.apply) return `${name(e.apply)}(${e.arguments.map(expression).join(", ")})`;
    unsupported(`expression of type ${e.type}`);
  }

  for (const f of ir.functions) {
    if (f.needs.length || f.method) unsupported(`methods or needs in ${f.name}`);
    const params = f.params.map(p => `${name(p.name)}: ${type(p.type)}`);
    const lines = f.steps.map(s => {
      if (!s.let || !s.value) unsupported(`step in ${f.name}`);
      return `let ${name(s.let)}: ${type(s.type)} = ${expression(s.value)}`;
    });
    lines.push(expression(f.returnValue));
    declarations.push(`${f.entry ? "pub" : "priv"} fn ${name(f.name)}(${params.join(", ")}) -> ${type(f.result)} {
    ${lines.join("\n    ")}
}`);
  }
  return declarations.join("\n\n") + "\n";
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  try {
    process.stdout.write(generate(JSON.parse(readFileSync(0, "utf8"))));
  } catch (error) {
    console.error(error.message);
    process.exitCode = 1;
  }
}
