// Reference rendering for matches and folds in checked IR.
// The native conformance checks also compile and run each emitted program.
import assert from "node:assert/strict";

const indentBy = { go: "\t", java: "  ", rust: "    ", typescript: "  " };
const upper = (name) => name[0].toUpperCase() + name.slice(1);
const snake = (name) => name.replace(/([A-Z])([A-Z][a-z])/g, "$1_$2")
  .replace(/([a-z0-9])([A-Z])/g, "$1_$2").toLowerCase();
const rustFieldName = (name) => {
  const normalized = snake(name);
  return rustReserved.has(normalized) ? normalized + "_" : normalized;
};
const localName = (target, name, program) => {
  if (target === "rust") {
    let normalized = rustFieldName(name);
    while (normalized === "result" || normalized === "answers" ||
      program.functions.some((fn) => !fn.method && snake(fn.name) === normalized)) normalized += "_";
    return normalized;
  }
  return target === "java" && name === "final" ? "final_" : name;
};
const refKey = (value) => `${value.kind}:${value.ref}`;

class UnsupportedMatch extends Error {}

function cover(condition, explanation) {
  if (!condition) throw new UnsupportedMatch(explanation);
}

function type(program, name) {
  const found = program.types.find((candidate) => candidate.name === name);
  cover(found, `missing IR type ${name}`);
  return found;
}

const primitiveNames = {
  int: { go: "int32", java: "int", rust: "i32", typescript: "number" },
  long: { go: "int64", java: "long", rust: "i64", typescript: "bigint" },
};
const isPrimitive = (name) => name === "int" || name === "long";
const emittedType = (target, name) => isPrimitive(name) ? primitiveNames[name][target] : name;

function globalValue(value, context) {
  const { program, fn, target } = context;
  const declaration = program.values?.find(({ name }) => name === value.ref);
  cover(declaration?.file === fn.file && declaration?.type === value.type,
    "expected a value declared in the same module");
  if (target === "go") return goExportName(program, value.ref);
  if (target === "rust") return `${value.type}::clone(&${snake(value.ref).toUpperCase()})`;
  return value.ref;
}

function integerLiteral(value, context) {
  const { type: name } = value;
  const { target, program } = context;
  const long = "long" in value;
  const primitive = isPrimitive(name);
  const stored = primitive ? name : type(program, name).stored;
  cover(long ? stored === "long" && /^-?\d+$/.test(value.long)
    : stored === "int" && Number.isInteger(value.number) && value.number >= -2147483648 && value.number <= 2147483647,
  "expected a signed integer literal");
  const digits = long ? value.long : String(value.number);
  if (target === "go") return digits;
  if (target === "java") {
    const literal = digits + (long ? "L" : "");
    return primitive ? literal : `new ${name}(${literal})`;
  }
  if (target === "rust") {
    const minimum = long ? "-9223372036854775808" : "-2147483648";
    const width = long ? "i64" : "i32";
    const literal = digits === minimum ? `${width}::MIN` : digits + (primitive ? width : "");
    return primitive ? literal : `${name}(${literal})`;
  }
  const literal = digits + (long ? "n" : "");
  return primitive ? literal : `${literal} as ${name}`;
}

function primitiveOperand(value, width, context) {
  const { target, program } = context;
  const primitive = isPrimitive(value.type);
  cover((primitive ? value.type : type(program, value.type).stored) === width,
    "expected an operand stored at the declared width");
  if (target === "rust" && ("ref" in value || "part" in value)) {
    const path = place(value, context);
    return primitive ? path : `${path}.0`;
  }
  const text = expression(value, context);
  if (primitive || target === "typescript") return text;
  if (target === "go") return `${emittedType(target, width)}(${text})`;
  return target === "java" ? `${text}.value()` : `${text}.0`;
}

function primitiveArithmetic(value, method, context) {
  const { target } = context;
  const { type: width, call } = value;
  const left = primitiveOperand(value.left, width, context);
  const right = primitiveOperand(value.right, width, context);
  if (target === "rust") {
    const operation = { plus: "add", minus: "sub", times: "mul", divide: "div" }[method];
    return `${left}.wrapping_${operation}(${right})`;
  }
  if (target !== "typescript") return `(${left} ${call} ${right})`;
  if (width === "long") return `BigInt.asIntN(64, (${left}) ${call} (${right}))`;
  if (call === "*") return `Math.imul(${left}, ${right})`;
  if (call === "/") {
    return `((a: number, b: number): number => { if (b === 0) throw new RangeError("division by zero"); return Math.trunc(a / b) | 0; })(${left}, ${right})`;
  }
  return `((${left}) ${call} (${right}))`;
}

function conversion(value, context) {
  const { target, program } = context;
  const width = type(program, value.type).stored;
  cover(isPrimitive(width), "expected an integer conversion");
  const operand = primitiveOperand(value.convert, width, context);
  if (target === "typescript") {
    const primitive = isPrimitive(value.convert.type) ? operand : `${operand} as ${emittedType(target, width)}`;
    return `(${primitive} as ${value.type})`;
  }
  if (target === "java") return `new ${value.type}(${operand})`;
  return `${value.type}(${operand})`;
}

function recordExpression(value, context) {
  const { program, target } = context;
  const declared = type(program, value.type).parts;
  cover(declared && value.parts.length === declared.length, "expected the declared record parts");
  const fields = value.parts.map(({ name, value }) => [name, expression(value, context)]);
  if (target === "java") {
    const byName = new Map(fields);
    const args = declared.map(({ name }) => byName.get(name));
    cover(args.every((arg) => arg !== undefined), "missing a declared record part");
    return `new ${value.type}(${args.join(", ")})`;
  }
  if (target === "go") return `${value.type}{${fields.map(([name, value]) => `${upper(name)}: ${value}`).join(", ")}}`;
  if (target === "rust") return `${value.type} { ${fields.map(([name, value]) => `${rustFieldName(name)}: ${value}`).join(", ")} }`;
  return `{ ${fields.map(([name, value]) => `${name}: ${value}`).join(", ")} }`;
}

function tag(context, name, variant, fields = []) {
  const { target, program } = context;
  if (target === "go") return `${name}_${upper(variant)}{${fields.map(([field, value]) => `${upper(field)}: ${value}`).join(", ")}}`;
  if (target === "java") return `new ${name}.${javaChoiceName(program, variant)}(${fields.map(([, value]) => value).join(", ")})`;
  if (target === "typescript") {
    return `{ ${[`$tag: ${JSON.stringify(variant)}`, ...fields.map(([field, value]) => `${field}: ${value}`)].join(", ")} }`;
  }
  const prefix = `${name}::${upper(variant)}`;
  return fields.length ? `${prefix} { ${fields.map(([field, value]) => `${rustFieldName(field)}: ${value}`).join(", ")} }` : prefix;
}

function place(value, context) {
  if ("ref" in value) {
    const name = context.bindings.get(refKey(value));
    cover(name, `unbound IR reference ${value.ref}`);
    return name;
  }
  cover("part" in value, "expected a reference or field path");
  const refined = context.fields.get(`${refKey(value.of)}:${value.part}`);
  if (refined) return refined;
  const base = place(value.of, context);
  if (context.target === "go") return `${base}.${upper(value.part)}`;
  if (context.target === "java") return `${base}.${value.part}()`;
  return `${base}.${context.target === "rust" ? rustFieldName(value.part) : value.part}`;
}

function rangeExpression(value, context) {
  const { target, program } = context;
  const { type: name, range, at } = value;
  const item = type(program, name).range;
  cover(item && name === range && value.start.type === item && value.end.type === item &&
    Number.isInteger(at?.line) && Number.isInteger(at?.column), "expected two range bounds of the declared item type");
  const start = expression(value.start, context);
  const end = expression(value.end, context);
  const { line, column } = at;
  if (target === "go") {
    return `BmRange_(${start}, ${end}, ${line}, ${column}, func(start, end ${item}) ${name} { return ${name}{Start: start, End: end} })`;
  }
  if (target === "java") {
    return `Show.range(${start}, ${end}, ${line}, ${column}, ${item}::value, ${name}::new)`;
  }
  const diagnostic = `line ${line}, column ${column}: cannot create range: start`;
  if (target === "rust") {
    return `{ let (_start, _end) = (${start}, ${end}); if _start > _end { panic!("${diagnostic} {} is greater than end {}", _start.0, _end.0) } ${name} { start: _start, end: _end } }`;
  }
  return `((start: ${item}, end: ${item}) => {
    if (start > end) throw new globalThis.RangeError(\`${diagnostic} \${start} is greater than end \${end}\`);
    return { start, end };
  })(${start}, ${end})`;
}

function methodName(target, method) {
  if (target === "go") return upper(method) + (["plus", "minus", "divide"].includes(method) ? "_" : "");
  if (target === "rust") {
    const name = snake(method);
    return name === "append" ? "append_" : name;
  }
  return method;
}

function helperCall(value, context) {
  const { target, program, fn } = context;
  const helper = program.functions.find(({ name }) => name === value.apply);
  cover(helper && !helper.entry && helper.needs.length === 0, "expected a pure helper");
  const args = value.arguments.map((arg) => expression(arg, context));
  if (helper.method) {
    const [owner, method] = helper.name.split(".");
    cover(method && value.arguments[0]?.type === helper.params[0]?.type, "expected the declared method receiver");
    if (target === "typescript") return `${owner}.${method}(${args.join(", ")})`;
    const [receiver, ...rest] = args;
    return `${receiver}.${methodName(target, method)}(${rest.join(", ")})`;
  }
  const prefix = target === "java" && helper.file !== fn.file ? `${javaOwner(program, helper)}.` : "";
  const name = prefix + declarations[target].name(program, helper);
  return `${name}(${args.join(", ")})`;
}

function expression(value, context) {
  const { target, program } = context;
  if ("tag" in value) {
    cover(context.explicit || value.parts.length === 0, "expected a tag without fields");
    let fields = value.parts;
    if (target === "java" && fields.length) {
      const choice = type(program, value.type).choices?.find(({ tag }) => tag === value.tag);
      cover(choice, "expected a declared choice");
      fields = choice.parts.map(({ name }) => fields.find((part) => part.name === name));
    }
    return tag(context, value.type, value.tag, fields.map(({ name, value }) => [name, expression(value, context)]));
  }
  if (context.explicit && "parts" in value) return recordExpression(value, context);
  if (context.explicit && "convert" in value) return conversion(value, context);
  if (context.explicit && value.kind === "value" && "ref" in value) return globalValue(value, context);
  if (context.explicit && ("number" in value || "long" in value)) return integerLiteral(value, context);
  if (context.explicit && "call" in value) {
    const method = { "+": "plus", "-": "minus", "*": "times", "/": "divide" }[value.call];
    cover(value.kind === "primitive" && method, "expected primitive integer arithmetic");
    if (isPrimitive(value.type)) return primitiveArithmetic(value, method, context);
    cover(isPrimitive(type(program, value.type).stored) &&
      value.left.type === value.type && value.right.type === value.type,
      "expected arithmetic on a declared integer type");
    const left = expression(value.left, context);
    const right = expression(value.right, context);
    if (target === "go") {
      const receiver = "number" in value.left || "long" in value.left ? `${value.type}(${left})` : left;
      return `${receiver}.${upper(method)}(${right})`;
    }
    if (target === "java") return `${left}.${method}(${right})`;
    if (target === "rust") {
      const operand = (expr, text) => "call" in expr ? `(${text})` : text;
      return `${operand(value.left, left)} ${value.call} ${operand(value.right, right)}`;
    }
    return `${method}${value.type}(${left}, ${right})`;
  }
  if (context.explicit && "list" in value) {
    const item = type(program, value.type).list;
    cover(item && value.list.every((element) => element.type === item), "expected the declared list item type");
    const elements = value.list.map((element) => expression(element, context)).join(", ");
    if (target === "go") return `${value.type}{${elements}}`;
    if (target === "java") return `new ${value.type}(java.util.List.of(${elements}))`;
    if (target === "rust") return `${value.type}(${value.list.length ? `vec![${elements}]` : "Vec::new()"})`;
    return `[${elements}] as readonly ${item}[] as ${value.type}`;
  }
  if (context.explicit && "range" in value) return rangeExpression(value, context);
  if (context.explicit && "apply" in value) return helperCall(value, context);
  if (context.explicit && "append" in value) {
    const item = type(program, value.type).list;
    cover(item, "expected a list append");
    const list = expression(value.append, context);
    const last = expression(value.item, context);
    if (target === "go") return `BmAppend_(${list}, ${last})`;
    if (target === "java") return `new ${value.type}(Show.appendItem(${list}.value(), ${last}))`;
    if (target === "rust") return `${list}.append(${last})`;
    return `[...${list}, ${last}] as readonly ${item}[] as ${value.type}`;
  }
  if (context.explicit && value.part === "first" && type(program, value.of.type).list) {
    const base = place(value.of, context);
    if (target === "java") return `${base}.value().get(0)`;
    if (target === "rust") return `${base}.0[0].clone()`;
    return `${base}[0]${target === "typescript" ? "!" : ""}`;
  }
  const path = place(value, context);
  return target === "rust" ? `${path}.clone()` : path;
}

function comparison(subject, context) {
  const { compare, left, right } = subject;
  const a = place(left, context);
  const b = place(right, context);
  cover(left.type === right.type, "comparison operands have different IR types");
  const { stored, choices } = type(context.program, left.type);
  if (choices) {
    cover(compare === "==" || compare === "!=", "expected an equality between a value and a choice");
    if (context.target === "java") return `${compare === "!=" ? "!" : ""}${a}.equals(${b})`;
    if (context.target === "typescript") return `((${a}).$tag as string) ${compare}= ((${b}).$tag as string)`;
    return `${a} ${compare} ${b}`;
  }
  if (compare === "==" || compare === "!=") {
    cover(stored === "string", "expected a text equality predicate");
    if (context.target === "java") return `${compare === "!=" ? "!" : ""}${a}.equals(${b})`;
  } else {
    cover(["<", "<=", ">", ">="].includes(compare), "unsupported ordering predicate");
    cover(stored === "long" || (context.explicit && stored === "int"), "expected a signed integer comparison");
    if (context.target === "java") return `${a}.value() ${compare} ${b}.value()`;
  }
  return `${a} ${compare} ${b}`;
}

function contractBinding(target, name) {
  if (target === "typescript") return name;
  if (target === "rust") return snake(name);
  return name[0].toLowerCase() + name.slice(1);
}

function contractParameter(target, name) {
  const binding = contractBinding(target, name);
  if (target === "go") return `${binding} ${name}`;
  if (target === "java") return `${name} ${binding}`;
  if (target === "rust") return `${binding}: &mut dyn ${name}`;
  return `${binding}: ${name}`;
}

function hasLimits(program, name, seen = new Set()) {
  if (seen.has(name)) return false;
  seen.add(name);
  const declaration = program.types.find((candidate) => candidate.name === name);
  if (!declaration) return false;
  const { limits, parts = [], choices = [], list, range } = declaration;
  const children = [...parts, ...choices.flatMap((choice) => choice.parts)].map(({ type }) => type);
  const element = list ?? range;
  if (element) children.push(element);
  return Boolean(limits) || children.some((child) => hasLimits(program, child, seen));
}

function boundaryCheck(target, type, binding, description) {
  const where = JSON.stringify(description);
  if (target === "go") return `bmCheck_${type}(${binding}, ${where})`;
  if (target === "java") return `${type}.bmCheck_(${binding}, ${where});`;
  if (target === "rust") return `bm_check_${snake(type)}(&${binding}, ${where});`;
  return `$check${type}(${binding}, ${where});`;
}

function platformCall(step, context) {
  const { target, program, fn } = context;
  const contract = program.contracts.find(({ name }) => name === step.contract);
  const operation = contract?.operations.find(({ name }) => name === step.operation);
  cover(operation && fn.needs.includes(step.contract) && operation.params.length === step.arguments.length,
    "expected a call to a declared platform dependency");
  cover(step.let ? step.let !== "_" && step.type === operation.returns && step.type !== "unit" : operation.returns === "unit",
    "expected a bound platform result or a void operation");
  const args = step.arguments.map((arg, index) => {
    const parameter = operation.params[index];
    cover(parameter.type === "any" || parameter.type === arg.type, "platform argument type differs from IR");
    if (target === "rust" && parameter.type === "any") return `&${place(arg, context)}`;
    return expression(arg, context);
  });
  const method = target === "go" ? upper(step.operation) : target === "rust" ? snake(step.operation) : step.operation;
  return `${contractBinding(target, step.contract)}.${method}(${args.join(", ")})`;
}

function block(steps, result, outer, indent, ending, inLoop = false) {
  const context = { ...outer, bindings: new Map(outer.bindings) };
  const lines = [];
  for (const [index, step] of steps.entries()) {
    const isCall = "contract" in step;
    cover(!isCall || (context.explicit && context.fn.entry), "expected platform calls in a required entry function");
    const call = isCall ? platformCall(step, context) : null;
    if (call && !step.let) {
      lines.push(`${indent}${call}${context.target === "go" ? "" : ";"}`);
      continue;
    }
    cover(step.let, "expected an IR binding");
    const name = localName(context.target, step.let, context.program);
    const key = `local:${step.let}`;
    cover(!context.bindings.has(key), "expected a fresh IR binding");
    const guarded = call && hasLimits(context.program, step.type);
    const rustTail = context.target === "rust" && !guarded && !inLoop &&
      index === steps.length - 1 && refKey(result) === key;
    if (call && rustTail) return lines.concat(`${indent}${ending(call)}`);
    if ("value" in step || call) {
      const value = call ?? (isPrimitive(step.type)
        ? primitiveOperand(step.value, step.type, context) : expression(step.value, context));
      if (rustTail && context.explicit) return lines.concat(`${indent}${ending(value)}`);
      const type = emittedType(context.target, step.type);
      switch (context.target) {
        case "go": lines.push(`${indent}var ${name} ${type} = ${value}`); break;
        case "java": lines.push(`${indent}final ${type} ${name} = ${value};`); break;
        case "rust": lines.push(`${indent}let ${name}: ${type} = ${value};`); break;
        case "typescript": lines.push(`${indent}const ${name}: ${type} = ${value};`); break;
      }
      if (guarded) lines.push(indent + boundaryCheck(context.target, step.type, name, `${step.contract}.${step.operation}`));
    } else {
      cover(step.match || (context.explicit && step.for), "expected an immutable binding, selection, or fold");
      if (context.target === "rust") {
        const value = step.match ? rustSelect(step, context, indent) : renderFold(step, context, indent);
        if (rustTail) return lines.concat(value);
        cover(context.explicit, "expected Rust's selection in tail position");
        value[0] = `${indent}let ${name}: ${step.type} = ${value[0].slice(indent.length)}`;
        value[value.length - 1] += ";";
        lines.push(...value);
      } else if (step.for) {
        lines.push(...renderFold(step, context, indent));
      } else {
        lines.push(...switches[context.target](step, context, indent));
      }
    }
    context.bindings.set(key, name);
  }
  lines.push(`${indent}${ending(expression(result, context))}`);
  return lines;
}

function armTags(step, context) {
  const tags = "compare" in step.match ? ["holds", "fails"] :
    type(context.program, step.match.type).choices?.map(({ tag }) => tag);
  const cases = new Set(step.arms.map(({ tag }) => tag));
  cover(tags && tags.length === step.arms.length && tags.every((tag) => cases.has(tag)),
    "match must cover its declared choices");
}

function branchContext(step, context, binding) {
  if ("compare" in step.match) return context;
  const key = refKey(step.match);
  cover(context.bindings.has(key), "expected a match on a bound choice");
  return { ...context, bindings: new Map(context.bindings).set(key, binding) };
}

function goSelect(step, context, indent) {
  armTags(step, context);
  const inner = indent + "\t";
  const body = inner + "\t";
  const matched = `_matched_${step.let}`;
  const subject = step.match;
  const start = `${inner}switch ${matched} := any(`;
  const lines = [`${indent}var ${step.let} ${step.type} = func() ${step.type} {`];
  if ("compare" in subject) {
    lines.push(`${start}func() ${subject.type} {`,
      `${body}if ${comparison(subject, context)} {`,
      `${body}\treturn ${tag(context, subject.type, "holds")}`,
      `${body}}`, `${body}return ${tag(context, subject.type, "fails")}`, `${inner}}()).(type) {`);
  } else {
    lines.push(`${start}${expression(subject, context)}).(type) {`);
  }
  const scoped = branchContext(step, context, matched);
  for (const arm of step.arms) {
    lines.push(`${inner}case ${subject.type}_${upper(arm.tag)}:`, `${body}_ = ${matched}`,
      ...block(arm.steps, arm.result, scoped, body, (value) => `return ${value}`));
  }
  return lines.concat(`${inner}}`, `${inner}panic("No arm for the matched tag")`, `${indent}}()`);
}

function javaSelect(step, context, indent) {
  armTags(step, context);
  const inner = indent + "  ";
  const matched = `_matched_${step.let}`;
  const name = `_subject_${step.let}`;
  const subject = step.match;
  const value = "compare" in subject
    ? `(${comparison(subject, context)} ? ${tag(context, subject.type, "holds")} : ${tag(context, subject.type, "fails")})`
    : expression(subject, context);
  const lines = [`${indent}final ${subject.type} ${name} = ${value};`,
    `${indent}final ${step.type} ${step.let} = switch (${name}) {`];
  const scoped = branchContext(step, context, matched);
  for (const arm of step.arms) {
    lines.push(`${inner}case ${subject.type}.${javaChoiceName(context.program, arm.tag)} ${matched} -> {`,
      ...block(arm.steps, arm.result, scoped, inner + "  ", (value) => `yield ${value};`), `${inner}}`);
  }
  return lines.concat(`${indent}};`);
}

function tsSelect(step, context, indent) {
  armTags(step, context);
  const inner = indent + "  ";
  const name = `_subject_${step.let}`;
  const subject = step.match;
  const value = "compare" in subject
    ? type(context.program, subject.left.type).choices
      ? `(${comparison(subject, context)} ? { $tag: "holds" } : { $tag: "fails" })`
      : `((${place(subject.left, context)}) ${subject.compare === "==" || subject.compare === "!=" ? subject.compare + "=" : subject.compare} (${place(subject.right, context)}) ? { $tag: "holds" } : { $tag: "fails" })`
    : expression(subject, context);
  const lines = [`${indent}const ${step.let}: ${step.type} = ((): ${step.type} => {`,
    `${inner}const ${name} = (${value}) as ${subject.type};`, `${inner}switch (${name}.$tag) {`];
  const scoped = branchContext(step, context, name);
  for (const arm of step.arms) {
    lines.push(`${inner}  case ${JSON.stringify(arm.tag)}: {`,
      ...block(arm.steps, arm.result, scoped, inner + "    ", (value) => `return ${value};`),
      `${inner}  }`);
  }
  return lines.concat(`${inner}}`, `${inner}throw new Error("No arm for the matched tag");`, `${indent}})();`);
}

const switches = { go: goSelect, java: javaSelect, typescript: tsSelect };

function renderFold(step, context, indent) {
  const { target, program } = context;
  const collectionType = step.for.type;
  const { list, range } = type(program, collectionType);
  cover((list ?? range) === step.itemType, "expected a list or range fold with its declared item type");
  const collection = expression(step.for, context);
  const initial = expression(step.initial, context);
  const inner = indent + indentBy[target];
  const name = step.let;
  const rust = target === "rust";
  const item = localName(target, step.item, program);
  const accumulator = localName(target, step.accumulator, program);
  const values = rust ? "_items" : `_collection_${name}`;
  const state = rust ? "_state" : `_state_${name}`;
  const cursor = `_cursor_${name}`;
  const bindings = new Map(context.bindings).set(`local:${step.item}`, item)
    .set(`local:${step.accumulator}`, accumulator);
  const scoped = { ...context, bindings };
  const loop = (depth, end) => block(step.steps, step.result, scoped, depth, end, true);

  if (target === "go") {
    const body = inner + "\t";
    const iteration = range
      ? [`${inner}for ${cursor} := ${values}.Start; ${cursor} < ${values}.End; ${cursor}++ {`, `${body}${item} := ${cursor}`]
      : [`${inner}for _, ${item} := range ${values} {`];
    return [`${indent}var ${name} = func() ${step.type} {`, `${inner}${values} := ${collection}`,
      `${inner}${state} := ${initial}`, ...iteration,
      `${body}${accumulator} := ${state}`, `${body}_ = ${item}`, `${body}_ = ${accumulator}`,
      ...loop(body, (value) => `${state} = ${value}`),
      `${inner}}`, `${inner}return ${state}`, `${indent}}()`];
  }
  if (target === "java") {
    const storage = range && type(program, step.itemType).stored;
    cover(!range || storage === "int" || storage === "long", "expected a signed integer range");
    const iteration = range
      ? [`${indent}for (${storage} ${cursor} = ${values}.start().value(); ${cursor} < ${values}.end().value(); ${cursor}++) {`,
        `${inner}final ${step.itemType} ${item} = new ${step.itemType}(${cursor});`]
      : [`${indent}for (${step.itemType} ${item} : ${values}.value()) {`];
    return [`${indent}final ${collectionType} ${values} = ${collection};`,
      `${indent}${step.type} ${state} = ${initial};`, ...iteration,
      `${inner}final ${step.type} ${accumulator} = ${state};`,
      ...loop(inner, (value) => `${state} = ${value};`),
      `${indent}}`, `${indent}final ${step.type} ${name} = ${state};`];
  }
  if (target === "typescript") {
    const body = inner + "  ";
    const iteration = range
      ? [`${inner}for (let ${cursor} = ${values}.start; ${cursor} < ${values}.end; ${cursor}++) {`,
        `${body}const ${item} = ${cursor};`]
      : [`${inner}for (const ${item} of ${values}) {`];
    return [`${indent}const ${name}: ${step.type} = ((): ${step.type} => {`,
      `${inner}const ${values} = ${collection};`, `${inner}let ${state}: ${step.type} = ${initial};`,
      ...iteration, `${body}const ${accumulator} = ${state};`,
      ...loop(body, (value) => `${state} = ${value};`),
      `${inner}}`, `${inner}return ${state};`, `${indent}})();`];
  }
  const body = inner + "    ";
  const itemUsed = references(step, `local:${step.item}`);
  const iteration = range
    ? [`${inner}for ${itemUsed ? "_cursor" : "_"} in ${values}.start.0..${values}.end.0 {`,
      ...(itemUsed ? [`${body}let ${item} = ${step.itemType}(_cursor);`] : [])]
    : [`${inner}for ${itemUsed ? item : "_"} in ${values}.0 {`];
  const seed = references(step, `local:${step.accumulator}`) ? [`${body}let ${accumulator} = ${state};`] : [];
  return [`${indent}{`, `${inner}let ${values} = ${collection};`,
    `${inner}let mut ${state} = ${initial};`, ...iteration, ...seed,
    ...loop(body, (value) => `${state} = ${value};`),
    `${inner}}`, `${inner}${state}`, `${indent}}`];
}

function projectedFields(value, subject, fields = new Set()) {
  if (value && typeof value === "object") {
    if (value.of?.ref === subject.ref && value.of?.kind === subject.kind) fields.add(value.part);
    for (const child of Object.values(value)) projectedFields(child, subject, fields);
  }
  return fields;
}

function rustSelect(step, context, indent) {
  armTags(step, context);
  const inner = indent + "    ";
  const subject = step.match;
  if ("compare" in subject) {
    const branch = (tag) => {
      const arm = step.arms.find((arm) => arm.tag === tag);
      return block(arm.steps, arm.result, context, inner, (value) => value);
    };
    return [`${indent}if ${comparison(subject, context)} {`, ...branch("holds"),
      `${indent}} else {`, ...branch("fails"), `${indent}}`];
  }

  cover(context.bindings.has(refKey(subject)), "expected a bound Rust match subject");
  const lines = [`${indent}match ${expression(subject, context)} {`];
  const id = ++context.switches.count;
  const choices = type(context.program, subject.type).choices;
  for (const arm of step.arms) {
    const fields = new Map(context.fields);
    const parts = choices.find(({ tag }) => tag === arm.tag).parts;
    const used = projectedFields(arm, subject);
    const pattern = parts.filter(({ name }) => used.has(name)).map(({ name }) => {
      const field = rustFieldName(name);
      const binding = `_m${id}_${field}`;
      fields.set(`${refKey(subject)}:${name}`, binding);
      return `${field}: ${binding}`;
    });
    if (pattern.length !== parts.length) pattern.push("..");
    const variant = `${subject.type}::${upper(arm.tag)}`;
    const head = pattern.length ? `${variant} { ${pattern.join(", ")} }` : variant;
    const scoped = { ...context, fields };
    if (arm.steps.length === 0) {
      lines.push(`${inner}${head} => ${expression(arm.result, scoped)},`);
    } else {
      lines.push(`${inner}${head} => {`,
        ...block(arm.steps, arm.result, scoped, inner + "    ", (value) => value), `${inner}}`);
    }
  }
  return lines.concat(`${indent}}`);
}

const targets = {
  go: {
    param: ({ name, type }) => `${name} ${type}`,
    header: (name, params, result) => `func ${name}(${params}) ${result} {`,
    ending: (value) => `return ${value}`, namespace: "" },
  java: {
    param: ({ name, type }) => `${type} ${name}`,
    header: (name, params, result) => `  public static ${result} ${name}(${params}) {`,
    ending: (value) => `return ${value};`, namespace: "  " },
  typescript: {
    param: ({ name, type }) => `${name}: ${type}`,
    header: (name, params, result) => `export function ${name}(${params}): ${result} {`,
    ending: (value) => `return ${value};`, namespace: "" },
  rust: {
    param: ({ name, type }) => `${name}: ${type}`,
    header: (name, params, result) => `pub fn ${name}(${params}) -> ${result} {`,
    ending: (value) => value, namespace: "" },
};

function hasFold(steps) {
  return steps.some((step) => step.for || step.arms?.some((arm) => hasFold(arm.steps)));
}

function referenceFunction(target, program, fn, requirement) {
  const final = fn.steps.at(-1);
  cover((!fn.method || requirement === "function") && (fn.entry || fn.needs.length === 0),
    "expected a standalone function or a required method");
  if (requirement === "fold") cover(hasFold(fn.steps), "expected a function with a fold");
  else if (requirement !== "function") cover(!fn.entry && final?.match, "expected a pure function ending in a selection");
  const { param, header, ending, namespace } = targets[target];
  const names = new Map(fn.params.map(({ name }) => [`param:${name}`, localName(target, name, program)]));
  const context = { target, program, fn, explicit: Boolean(requirement),
    bindings: names, fields: new Map(), switches: { count: 0 } };
  const explicitParameters = fn.params.map((part) => param({ ...part, name: names.get(`param:${part.name}`) }));
  const parameters = [...fn.needs.map((name) => contractParameter(target, name)), ...explicitParameters];
  if (fn.method) return referenceMethod(context, explicitParameters, ending);
  const indent = namespace + indentBy[target];
  const boundary = fn.entry ? fn.params.filter((part) => hasLimits(program, part.type)).map((part) =>
    indent + boundaryCheck(target, part.type, names.get(`param:${part.name}`), `${fn.name}: ${part.name}`)) : [];
  return [
    header(declarations[target].name(program, fn), parameters.join(", "), fn.result),
    ...boundary,
    ...block(fn.steps, fn.returnValue, context, indent, ending),
    `${namespace}}`,
  ].join("\n");
}

function referenceMethod(context, [receiver, ...parameters], ending) {
  const { target, fn, bindings } = context;
  const name = methodName(target, fn.name.split(".")[1]);
  const { type: owner, name: sourceBinding } = fn.params[0];
  const binding = bindings.get(`param:${sourceBinding}`);
  const params = parameters.join(", ");
  if (target === "go") {
    return [`func (${receiver}) ${name}(${params}) ${fn.result} {`,
      ...block(fn.steps, fn.returnValue, context, "\t", ending), "}"].join("\n");
  }
  if (target === "java") {
    return [`public ${fn.result} ${name}(${params}) {`, `  final ${owner} ${binding} = this;`,
      ...block(fn.steps, fn.returnValue, context, "  ", ending), "}"].join("\n");
  }
  if (target === "rust") {
    return [`pub fn ${name}(${["self", ...parameters].join(", ")}) -> ${fn.result} {`, `    let ${binding} = self;`,
      ...block(fn.steps, fn.returnValue, context, "    ", ending), "}"].join("\n");
  }
  return [`export const ${owner} = {`, `  ${name}(${[receiver, ...parameters].join(", ")}): ${fn.result} {`,
    ...block(fn.steps, fn.returnValue, context, "    ", ending), "  },", "};"].join("\n");
}

// Go's reserved identifiers and the extra names taken by the writer.
const goReserved = new Set(`break case chan const continue default defer else fallthrough
  for func go goto if import interface map package range return select struct switch type var
  any append bool byte cap clear close complex complex64 complex128 copy delete error false
  float32 float64 imag int int8 int16 int32 int64 iota len make max min new nil panic print
  println real recover rune string true uint uint8 uint16 uint32 uint64 uintptr comparable
  main init fmt strings show os generated record tests answers`.split(/\s+/));

function goImplementationNames(program) {
  return [...program.contracts.map(({ name }) => name + "Impl"),
    ...program.functions.filter(({ entry }) => entry).map(({ name }) => upper(name)),
    "Show", "BoundaryError"];
}

function goExportName(program, name) {
  const occupied = new Set([...program.types, ...program.contracts].map(({ name }) => name)
    .concat(goImplementationNames(program)));
  let exported = upper(name);
  while (occupied.has(exported)) exported += "_";
  return exported;
}

function ordinaryGoNames(program, fn) {
  const implementationNames = goImplementationNames(program);
  if (fn.entry && [...program.types, ...program.contracts].some(({ name }) => name === upper(fn.name))) return false;
  const contractParameters = program.contracts.map(({ name }) => name[0].toLowerCase() + name.slice(1));
  if (fn.params.some(({ name }) => goReserved.has(name) || contractParameters.includes(name))) return false;

  function visit(value) {
    if (!value || typeof value !== "object") return true;
    if (value.let && (goReserved.has(value.let) || contractParameters.includes(value.let))) return false;
    if (value.type && implementationNames.includes(value.type)) {
      return false;
    }
    if (value.part === "plus" || value.part === "minus") return false;
    return Object.values(value).every(visit);
  }
  return !implementationNames.includes(fn.result) && visit(fn);
}

// The portable spelling in this subset is independent of contextual
// renaming. Leave declarations requiring name allocation to conformance.
const javaReserved = new Set(`abstract assert boolean break byte case catch char class const continue
  default do double else enum extends final finally float for goto if implements import instanceof
  int interface long native new package private protected public return short static strictfp super
  switch synchronized this throw throws transient try void volatile while true false null var yield
  record sealed permits when toString hashCode equals getClass notify notifyAll wait clone finalize
  main args java show generated answers`.split(/\s+/));
const rustReserved = new Set(`as async await break const continue crate dyn else enum extern false fn
  for if impl in let loop match mod move mut pub ref return self static struct super trait true type
  unsafe use where while abstract become box do final gen macro override priv try typeof unsized
  virtual yield union macro_rules raw safe`.split(/\s+/));
const rustReservedTypes = new Set(`Self String Vec Box Option Some None Result Ok Err Clone Copy Debug
  Default Drop Eq PartialEq Ord PartialOrd Hash Send Sync Sized Unpin Fn FnMut FnOnce From Into TryFrom
  TryInto Iterator IntoIterator DoubleEndedIterator ExactSizeIterator Extend FromIterator ToString
  ToOwned AsRef AsMut Show BoundaryError Answers`.split(/\s+/));

const javaClass = (file) => file.split(/[._]/).filter(Boolean).map(upper).join("");
const rustModule = (file) => snake(file).replace(/[^a-z0-9]/g, "_");

function references(value, key) {
  if (!value || typeof value !== "object") return false;
  if ("ref" in value && refKey(value) === key) return true;
  return Object.values(value).some((child) => references(child, key));
}

function javaImplementationNames(program) {
  return new Set([...program.contracts.map(({ name }) => name + "Impl"),
    ...program.functions.filter(({ entry }) => entry).map(({ name }) => upper(name)),
    "Program", "Show", "BoundaryError"]);
}

function javaChoiceName(program, tag) {
  const occupied = new Set([...program.types, ...program.contracts].map(({ name }) => name));
  let name = upper(tag);
  while (occupied.has(name)) name += "_";
  return name;
}

function javaOwner(program, fn) {
  if (!program.files?.length || !fn.file) return "Program";
  const reserved = javaImplementationNames(program);
  const taken = new Set(reserved);
  for (const { name: type } of [...program.types, ...program.contracts]) {
    let name = type;
    while (reserved.has(name)) name += "_";
    taken.add(name);
  }
  let name = javaClass(fn.file);
  while (taken.has(name)) name += "_";
  return name;
}

function ordinaryJavaNames(program, fn) {
  const contractNames = program.contracts.map(({ name }) => name[0].toLowerCase() + name.slice(1));
  const reserved = (name) => javaReserved.has(name) || contractNames.includes(name);
  const implementationNames = javaImplementationNames(program);
  if (reserved(fn.name)) return false;

  function visit(value) {
    if (!value || typeof value !== "object") return true;
    if ((value.let !== "final" && reserved(value.let)) || reserved(value.part) ||
      (!(value.kind === "local" && value.ref === "final") && reserved(value.ref))) return false;
    if (value.type && implementationNames.has(value.type)) return false;
    return Object.values(value).every(visit);
  }
  return !implementationNames.has(fn.result) && fn.params.every(({ name }) => !reserved(name)) && visit(fn);
}

function ordinaryRustNames(program, fn) {
  const name = snake(fn.name);
  if (rustReserved.has(name) || program.functions.filter((other) => snake(other.name) === name).length !== 1) {
    return false;
  }
  const module = fn.file && rustModule(fn.file);
  if (module && rustReserved.has(module)) return false;
  if (fn.params.some((param) => !references(fn, `param:${param.name}`))) return false;

  function visit(value) {
    if (!value || typeof value !== "object") return true;
    if (value.tag === "self" || (value.type && rustReservedTypes.has(value.type))) return false;
    return Object.values(value).every(visit);
  }
  return !rustReservedTypes.has(fn.result) && visit(fn);
}

const declarations = {
  go: { ordinary: ordinaryGoNames, name: (program, fn) => fn.entry ? upper(fn.name) : goExportName(program, fn.name),
    file: (program, fn) => program.files?.length ? `${fn.file?.replaceAll(".", "_") || "builtin"}.go` : "buttermilk.go" },
  java: { ordinary: ordinaryJavaNames, name: (_program, fn) => fn.name,
    file: (program, fn) => `${javaOwner(program, fn)}.java` },
  typescript: { ordinary: () => true, name: (_program, fn) => fn.name,
    file: (program, fn) => program.files?.length ? `${fn.file?.replaceAll(".", "_") || "builtin"}.ts` : "index.ts" },
  rust: { ordinary: ordinaryRustNames, name: (_program, fn) => snake(fn.name),
    file: (_program, fn) => `src/${fn.file ? rustModule(fn.file) : "builtin"}.rs` },
};

// Only type occurrences take the new spelling. Source-level function and
// value names stay available for local/import lookup and requirement checks.
function withTargetTypeNames(target, program) {
  if (target !== "go" && target !== "java") return program;
  const reserved = target === "go" ? new Set(goImplementationNames(program)) : javaImplementationNames(program);
  const renamed = new Map();
  for (const { name } of program.types) {
    let emitted = name;
    while (reserved.has(emitted)) emitted += "_";
    if (emitted !== name) renamed.set(name, emitted);
  }
  if (!renamed.size) return program;
  const typeKeys = new Set(["type", "itemType", "list", "range", "result", "returns"]);
  const renameType = (name) => renamed.get(name) ?? name;
  function visit(value) {
    if (Array.isArray(value)) return value.map(visit);
    if (!value || typeof value !== "object") return value;
    return Object.fromEntries(Object.entries(value).map(([key, field]) => [key,
      typeKeys.has(key) && typeof field === "string" ? renameType(field) : visit(field)]));
  }
  const mapped = visit(program);
  mapped.types = mapped.types.map((declaration) => ({ ...declaration, name: renameType(declaration.name) }));
  return mapped;
}

export function referenceMatches(target, ir, required) {
  const program = withTargetTypeNames(target, ir);
  const description = declarations[target];
  const requirements = new Map();
  for (const name of required) {
    if (name.startsWith("module:")) {
      const module = name.slice(7);
      const functions = program.functions.filter((fn) => fn.file === module);
      assert.ok(functions.length, `missing required module ${module} in the IR`);
      for (const fn of functions) requirements.set(fn.name, "function");
    } else if (name.startsWith("fold:")) {
      requirements.set(name.slice(5), "fold");
    } else {
      requirements.set(name, "match");
    }
  }
  const matches = [];
  for (const fn of program.functions) {
    try {
      cover(description.ordinary(program, fn), `expected names that need no ${target} renaming`);
      const requirement = requirements.get(fn.name);
      if (target === "typescript" && !requirement) continue;
      const source = referenceFunction(target, program, fn, requirement);
      const receiver = fn.method ? fn.params[0].type : undefined;
      const name = receiver ? methodName(target, fn.name.split(".")[1]) : description.name(program, fn);
      const file = receiver && target === "java" ? `${receiver}.java` : description.file(program, fn);
      matches.push({ file, name, receiver, irName: fn.name, source });
    } catch (error) {
      if (!(error instanceof UnsupportedMatch) || requirements.has(fn.name)) throw error;
    }
  }
  for (const name of requirements.keys()) {
    assert.ok(matches.some(({ irName }) => irName === name), `missing required control flow function ${name} in the IR`);
  }
  return matches;
}
