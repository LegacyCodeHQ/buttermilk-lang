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

function declarationName(id) {
  name(id);
  return "Bm" + id;
}

function variant(id) {
  name(id);
  return id[0].toUpperCase() + id.slice(1);
}

export function generate(ir) {
  if (ir.version !== "0.0.0") unsupported(`IR version ${ir.version}`);
  if (ir.files.length !== 1) unsupported("multiple files");
  const contracts = ir.contracts ?? [];
  const services = new Map(contracts.map(c => [c.name, declarationName(c.name)]));
  const types = new Map(ir.types.map(t => [t.name, declarationName(t.name)]));
  const values = new Set(ir.values.map(value => value.name));
  const choices = new Map(ir.types.filter(t => t.choices?.length).map(t => [t.name, t.choices]));

  function type(id) {
    return types.get(id) ?? unsupported(`type ${id}`);
  }

  function service(id) {
    return services.get(id) ?? unsupported(`unknown platform contract ${id}`);
  }

  function parameters(params) {
    return params.map(p => `${name(p.name)}: ${type(p.type)}`).join(", ");
  }

  const declarations = ir.types.map(t => {
    if (t.limits || t.platform) unsupported(`type ${t.name}`);
    if (t.choices?.length) {
      const variants = t.choices.map(choice => {
        const fields = choice.parts.map(part => type(part.type));
        const payload = fields.length ? `(${fields.join(", ")})` : "";
        return `    ${variant(choice.tag)}${payload},`;
      });
      return `@derive(Copy)
pub enum ${type(t.name)} {
${variants.join("\n")}
}`;
    }
    let fields;
    if (t.stored === "int") {
      fields = ["    pub value: i32,"];
    } else if (t.parts?.length && !t.stored) {
      fields = t.parts.map(part => `    pub ${name(part.name)}: ${type(part.type)},`);
    } else {
      unsupported(`type ${t.name}`);
    }
    return `@derive(Copy)
pub struct ${type(t.name)} {
${fields.join("\n")}
}`;
  });

  for (const contract of contracts) {
    const operations = contract.operations.map(operation => {
      if (operation.promises.length || operation.assumes.length) {
        unsupported(`promises or assumptions in ${contract.name}.${operation.name}`);
      }
      const result = operation.returns === "unit" ? "()" : type(operation.returns);
      return `    fn ${name(operation.name)}(${parameters(operation.params)}) -> ${result}`;
    });
    declarations.push(`pub service ${service(contract.name)} {
${operations.join("\n")}
}`);
  }

  function valueName(id) {
    name(id);
    if (!values.has(id)) unsupported(`unknown value ${id}`);
    return "bmvalue_" + id;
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
    if (e.kind === "value") return `${valueName(e.ref)}()`;
    if (e.tag !== undefined) {
      const choice = choices.get(e.type)?.find(candidate => candidate.tag === e.tag);
      if (!choice) unsupported(`choice ${e.type}.${e.tag}`);
      const constructor = `${type(e.type)}.${variant(e.tag)}`;
      if (!choice.parts.length) return constructor;
      // Buttermilk supplies named fields. Blood takes them in declaration order.
      const fields = choice.parts.map(part => {
        const field = e.parts.find(candidate => candidate.name === part.name);
        if (!field) unsupported(`missing payload field ${e.type}.${e.tag}.${part.name}`);
        return expression(field.value);
      });
      return `${constructor}(${fields.join(", ")})`;
    }
    if (e.part !== undefined) return `(${expression(e.of)}).${name(e.part)}`;
    if (e.parts) {
      const fields = e.parts.map(part => `${name(part.name)}: ${expression(part.value)}`);
      return `${type(e.type)} { ${fields.join(", ")} }`;
    }
    if (e.kind === "primitive" && e.call === "-") {
      return `${subtract(e.type)}(${expression(e.left)}, ${expression(e.right)})`;
    }
    if (e.apply) return `${name(e.apply)}(${e.arguments.map(expression).join(", ")})`;
    unsupported(`expression of type ${e.type}`);
  }

  // Closed, checked values are pure. Accessors preserve their value semantics
  // without requiring Blood to evaluate record expressions at compile time.
  for (const value of ir.values) {
    declarations.push(`priv fn ${valueName(value.name)}() -> ${type(value.type)} {
    ${expression(value.value)}
}`);
  }

  for (const f of ir.functions) {
    if (f.method) unsupported(`method ${f.name}`);
    const needs = f.needs.length ? ` needs { ${f.needs.map(service).join(", ")} }` : "";
    const lines = f.steps.map(s => {
      const value = s.contract
        ? `${service(s.contract)}.${name(s.operation)}(${s.arguments.map(expression).join(", ")})`
        : s.value && expression(s.value);
      if (s.let && value) return `let ${name(s.let)}: ${type(s.type)} = ${value}`;
      if (s.contract) return value;
      unsupported(`step in ${f.name}`);
    });
    lines.push(expression(f.returnValue));
    declarations.push(`${f.entry ? "pub" : "priv"} fn ${name(f.name)}(${parameters(f.params)}) -> ${type(f.result)}${needs} {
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
