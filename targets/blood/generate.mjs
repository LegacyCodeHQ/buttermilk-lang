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

const conditionType = "BmCondition_";
const escapes = { '"': '\\"', "\\": "\\\\", "$": "$$", "\n": "\\n", "\t": "\\t", "\r": "\\r" };

function localUses(node, counts = new Map()) {
  if (!node || typeof node !== "object") return counts;
  if (node.kind === "local") counts.set(node.ref, (counts.get(node.ref) ?? 0) + 1);
  for (const value of Object.values(node)) localUses(value, counts);
  return counts;
}

function stringLiteral(text) {
  const content = text.replace(/["\\$\u0000-\u001f\u007f-\u009f\u2028\u2029]/g, character =>
    escapes[character] ?? `\\u{${character.codePointAt(0).toString(16)}}`);
  return `"${content}"`;
}

export function generate(ir) {
  if (ir.version !== "0.0.0") unsupported(`IR version ${ir.version}`);
  if (ir.files.length !== 1) unsupported("multiple files");
  const contracts = ir.contracts ?? [];
  const services = new Map(contracts.map(c => [c.name, declarationName(c.name)]));
  const types = new Map(ir.types.map(t => [t.name, t.name === conditionType ? "bool" : declarationName(t.name)]));
  const stringTypes = new Set(ir.types.filter(t => t.stored === "string").map(t => t.name));
  const lists = new Map(ir.types.filter(t => t.list).map(t => [t.name, t.list]));
  const owned = new Set([...stringTypes, ...lists.keys()]);
  // A record or choice owns its strings and lists through any nested fields.
  let previousSize;
  do {
    previousSize = owned.size;
    for (const t of ir.types) {
      const fields = t.parts ?? t.choices?.flatMap(choice => choice.parts) ?? [];
      if (fields.some(field => owned.has(field.type))) owned.add(t.name);
    }
  } while (owned.size !== previousSize);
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

  const declarations = ir.types.filter(t => t.name !== conditionType).map(t => {
    if (t.limits || t.platform || t.nonEmpty) unsupported(`type ${t.name}`);
    const derive = owned.has(t.name) ? "" : "@derive(Copy)\n";
    if (t.choices?.length) {
      const variants = t.choices.map(choice => {
        const fields = choice.parts.map(part => type(part.type));
        const payload = fields.length ? `(${fields.join(", ")})` : "";
        return `    ${variant(choice.tag)}${payload},`;
      });
      return `${derive}pub enum ${type(t.name)} {
${variants.join("\n")}
}`;
    }
    let fields;
    if (t.stored === "int") {
      fields = ["    pub value: i32,"];
    } else if (t.stored === "string") {
      fields = ["    pub value: str,"];
    } else if (t.list) {
      fields = [`    pub value: Vec<${type(t.list)}>,`];
    } else if (t.parts?.length && !t.stored) {
      fields = t.parts.map(part => `    pub ${name(part.name)}: ${type(part.type)},`);
    } else {
      unsupported(`type ${t.name}`);
    }
    return `${derive}pub struct ${type(t.name)} {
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
    if (op.primitive && op.op === "append" && lists.has(op.type)) continue;
    if (!op.primitive || op.op !== "-") unsupported(`operation ${op.op}`);
    const item = type(op.type);
    declarations.push(`@overflow(wrap)
priv fn ${subtract(op.type)}(left: ${item}, right: ${item}) -> ${item} {
    ${item} { value: left.value - right.value }
}`);
  }

  // A binding or field still belongs to the source after an ordinary value use.
  function reference(path, id, borrowed) {
    return !borrowed && owned.has(id) ? `${path}.clone()` : path;
  }

  function argumentsFor(args) {
    return args.map(arg => expression(arg, true)).join(", ");
  }

  function expression(e, borrowed = false, moves = new Set()) {
    const own = value => expression(value, false, moves);
    if (Number.isInteger(e.number)) return `${type(e.type)} { value: ${e.number} }`;
    if (typeof e.text === "string") return `${type(e.type)} { value: ${stringLiteral(e.text)} }`;
    if (e.kind === "param" || e.kind === "local") {
      return reference(name(e.ref), e.type, borrowed || (e.kind === "local" && moves.has(e.ref)));
    }
    if (e.compare) {
      if (!["==", "!="].includes(e.compare) || !stringTypes.has(e.left.type)) {
        unsupported(`comparison ${e.compare} on ${e.left.type}`);
      }
      return `(${expression(e.left, true)}).value ${e.compare} (${expression(e.right, true)}).value`;
    }
    if (e.kind === "value") return `${valueName(e.ref)}()`;
    if (e.list) {
      const items = e.list.map(item => `bm_items.push(move ${own(item)})`);
      return `{ let bm_items = Vec.new<${type(lists.get(e.type))}>()\n${items.join("\n")}\n${type(e.type)} { value: bm_items } }`;
    }
    if (e.append) {
      return `{ let bm_list = ${own(e.append)}\nbm_list.value.push(move ${own(e.item)})\nbm_list }`;
    }
    if (e.tag !== undefined) {
      const choice = choices.get(e.type)?.find(candidate => candidate.tag === e.tag);
      if (!choice) unsupported(`choice ${e.type}.${e.tag}`);
      if (e.type === conditionType) return e.tag === "holds" ? "true" : "false";
      const constructor = `${type(e.type)}.${variant(e.tag)}`;
      if (!choice.parts.length) return constructor;
      // Buttermilk supplies named fields. Blood takes them in declaration order.
      const fields = choice.parts.map(part => {
        const field = e.parts.find(candidate => candidate.name === part.name);
        if (!field) unsupported(`missing payload field ${e.type}.${e.tag}.${part.name}`);
        return own(field.value);
      });
      return `${constructor}(${fields.join(", ")})`;
    }
    if (e.part !== undefined) {
      return reference(`(${expression(e.of, true)}).${name(e.part)}`, e.type, borrowed);
    }
    if (e.parts) {
      const fields = e.parts.map(part => `${name(part.name)}: ${own(part.value)}`);
      return `${type(e.type)} { ${fields.join(", ")} }`;
    }
    if (e.kind === "primitive" && e.call === "-") {
      return `${subtract(e.type)}(${expression(e.left)}, ${expression(e.right)})`;
    }
    if (e.apply) return `${name(e.apply)}(${argumentsFor(e.arguments)})`;
    unsupported(`expression of type ${e.type}`);
  }

  function body(steps, result, indent = "    ", ownedBindings = []) {
    const remaining = localUses([steps, result]);
    const locals = new Set(ownedBindings);
    function lastUses(node) {
      const current = localUses(node);
      const moves = new Set();
      for (const [id, count] of current) {
        const later = remaining.get(id) - count;
        remaining.set(id, later);
        if (locals.has(id) && count === 1 && later === 0) moves.add(id);
      }
      return moves;
    }
    const lines = steps.map(step => {
      const moves = lastUses(step);
      if (step.let) locals.add(step.let);
      const own = value => expression(value, false, moves);
      if (step.for) {
        if (!lists.has(step.for.type)) unsupported(`fold over ${step.for.type}`);
        const binding = name(step.let);
        const accumulator = name(step.accumulator);
        const collection = `collection_${binding}`;
        return `${indent}let ${binding}: ${type(step.type)} = {
${indent}    let ${collection} = ${own(step.for)}
${indent}    let ${accumulator}: ${type(step.type)} = ${own(step.initial)}
${indent}    for ${name(step.item)} in move ${collection}.value {
${indent}        ${accumulator} = {
${body(step.steps, step.result, indent + "            ", [step.item, step.accumulator])}
${indent}        }
${indent}    }
${indent}    ${accumulator}
${indent}}`;
      }
      if (step.match?.type === conditionType) {
        const holds = step.arms.find(arm => arm.tag === "holds");
        const fails = step.arms.find(arm => arm.tag === "fails");
        return `${indent}let ${name(step.let)}: ${type(step.type)} = if (${expression(step.match)}) {
${body(holds.steps, holds.result, indent + "    ")}
${indent}} else {
${body(fails.steps, fails.result, indent + "    ")}
${indent}}`;
      }
      const value = step.contract
        ? `${service(step.contract)}.${name(step.operation)}(${argumentsFor(step.arguments)})`
        : step.value && own(step.value);
      if (step.let && value) return `${indent}let ${name(step.let)}: ${type(step.type)} = ${value}`;
      if (step.contract) return indent + value;
      unsupported(`step binding ${step.let ?? "no value"}`);
    });
    lines.push(indent + expression(result, false, lastUses(result)));
    return lines.join("\n");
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
    declarations.push(`${f.entry ? "pub" : "priv"} fn ${name(f.name)}(${parameters(f.params)}) -> ${type(f.result)}${needs} {
${body(f.steps, f.returnValue)}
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
