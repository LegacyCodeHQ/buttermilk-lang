// Translation validation for standalone functions that return a match.
// Derive the expected observation from IR, independently of the emitter.
import assert from "node:assert/strict";
import { API } from "typescript/unstable/sync";
import { NodeFlags, SyntaxKind } from "typescript/unstable/ast";
import * as ast from "typescript/unstable/ast/is";
import { createScanner } from "typescript/unstable/ast/scanner";
import { createVirtualFileSystem } from "typescript/unstable/fs";
import { referenceMatches } from "../conformance/match-reference.mjs";

function describeValue(expr, bindings) {
  const ref = `${expr.kind}:${expr.ref}`;
  if (bindings.has(ref)) return { ref };
  if (expr.of) {
    const of = describeValue(expr.of, bindings);
    if (of) return { part: expr.part, of };
  }
  if (expr.tag && expr.parts?.length === 0) return { tag: expr.tag };
}

const comparisonTokens = new Map([
  ["==", SyntaxKind.EqualsEqualsEqualsToken],
  ["!=", SyntaxKind.ExclamationEqualsEqualsToken],
  ["<", SyntaxKind.LessThanToken],
  ["<=", SyntaxKind.LessThanEqualsToken],
  [">", SyntaxKind.GreaterThanToken],
  [">=", SyntaxKind.GreaterThanEqualsToken],
]);

function describeSubject(program, subject, bindings) {
  if ("compare" in subject) {
    const operator = comparisonTokens.get(subject.compare);
    const left = describeValue(subject.left, bindings);
    const right = describeValue(subject.right, bindings);
    if (operator && left && right) {
      return { predicate: { operator, left, right }, tags: ["holds", "fails"] };
    }
  } else {
    const value = describeValue(subject, bindings);
    const choices = program.types.find((type) => type.name === subject.type)?.choices;
    if (value?.ref && choices) return { value, tags: choices.map(({ tag }) => tag) };
  }
}

function describeCall(program, fn, call, bindings) {
  const contract = fn.needs.indexOf(call.contract);
  const operation = program.contracts.find((candidate) => candidate.name === call.contract)
    ?.operations.find((candidate) => candidate.name === call.operation);
  if (contract === -1 || operation?.returns !== "unit" || (call.let && call.let !== "_")) return;
  const arguments_ = call.arguments.map((argument) => describeValue(argument, bindings));
  if (arguments_.includes(undefined)) return;
  return { contract, operation: call.operation, arguments: arguments_ };
}

function describeBlock(program, fn, steps, result, outer) {
  const bindings = new Set(outer);
  const body = [];
  for (const step of steps) {
    const binding = `local:${step.let}`;
    if ("value" in step) {
      const value = describeValue(step.value, bindings);
      if (!value || bindings.has(binding)) return;
      body.push({ binding, value });
      bindings.add(binding);
    } else if ("match" in step) {
      const subject = describeSubject(program, step.match, bindings);
      if (!subject || bindings.has(binding) || subject.tags.length !== step.arms.length) return;
      const arms = new Map();
      for (const arm of step.arms) {
        if (arms.has(arm.tag) || !subject.tags.includes(arm.tag)) return;
        const branch = describeBlock(program, fn, arm.steps, arm.result, bindings);
        if (!branch) return;
        arms.set(arm.tag, branch);
      }
      body.push({ binding, subject, arms });
      bindings.add(binding);
    } else {
      const call = describeCall(program, fn, step, bindings);
      if (!call) return;
      body.push({ call });
    }
  }
  const value = describeValue(result, bindings);
  if (value) return { body, result: value };
}

function describeMatch(program, fn) {
  if (fn.method || (!fn.entry && fn.needs.length > 0)) return;
  const last = fn.steps.at(-1);
  if (!last?.match || fn.returnValue.kind !== "local" ||
      fn.returnValue.ref !== last.let || fn.returnValue.type !== last.type) return;
  const parameters = fn.params.map(({ name }) => `param:${name}`);
  const block = describeBlock(program, fn, fn.steps, fn.returnValue, parameters);
  if (!block) return;
  const file = fn.file ? fn.file.replaceAll(".", "_") : "builtin";
  return { name: fn.name, file: program.files?.length ? `${file}.ts` : "index.ts",
    contracts: fn.needs.length, parameters, block };
}

function runtimeExpression(node) {
  while (node && (ast.isParenthesizedExpression(node) || ast.isAsExpression(node))) node = node.expression;
  return node;
}

function identifier(node) {
  if (node && ast.isIdentifier(node)) return node.text;
}

function readTag(value) {
  if (!value || !ast.isObjectLiteralExpression(value) || value.properties.length !== 1) return;
  const tag = value.properties[0];
  if (ast.isPropertyAssignment(tag) && identifier(tag.name) === "$tag" && ast.isStringLiteral(tag.initializer)) {
    return tag.initializer.text;
  }
}

function readValue(node, bindings) {
  const value = runtimeExpression(node);
  const name = identifier(value);
  if (name) {
    const ref = bindings.get(name);
    if (ref) return { ref };
  }
  if (value && ast.isPropertyAccessExpression(value) && !value.questionDotToken) {
    const of = readValue(value.expression, bindings);
    const part = identifier(value.name);
    if (of && part) return { part, of };
  }
  const tag = readTag(value);
  if (tag) return { tag };
}

function constant(statement) {
  assert.ok(statement && ast.isVariableStatement(statement), "expected a const binding");
  const list = statement.declarationList;
  const flags = list.flags & (NodeFlags.Let | NodeFlags.Const | NodeFlags.Using);
  assert.equal(flags, NodeFlags.Const, "expected a const binding");
  assert.equal(list.declarations.length, 1, "expected exactly one const binding");
  const declaration = list.declarations[0];
  assert.ok(identifier(declaration.name) && declaration.initializer, "expected an initialized identifier");
  return { name: declaration.name.text, value: runtimeExpression(declaration.initializer) };
}

function readCall(statement, bindings, contracts) {
  assert.ok(ast.isExpressionStatement(statement), "expected a platform call");
  const call = runtimeExpression(statement.expression);
  assert.ok(call && ast.isCallExpression(call) && !call.questionDotToken, "expected a direct platform call");
  const callee = runtimeExpression(call.expression);
  assert.ok(callee && ast.isPropertyAccessExpression(callee) && !callee.questionDotToken,
    "expected a contract method");
  const receiver = identifier(runtimeExpression(callee.expression));
  return { contract: contracts.indexOf(receiver), operation: identifier(callee.name),
    arguments: [...call.arguments].map((argument) => readValue(argument, bindings)) };
}

function checkPredicate(value, expected, bindings) {
  assert.ok(ast.isConditionalExpression(value), "expected a comparison that produces a condition tag");
  const comparison = runtimeExpression(value.condition);
  assert.ok(comparison && ast.isBinaryExpression(comparison), "expected a binary comparison");
  assert.equal(comparison.operatorToken.kind, expected.operator, "comparison operator differs from IR");
  assert.deepEqual(readValue(comparison.left, bindings), expected.left, "left comparison operand differs from IR");
  assert.deepEqual(readValue(comparison.right, bindings), expected.right, "right comparison operand differs from IR");
  assert.equal(readTag(runtimeExpression(value.whenTrue)), "holds", "true comparison must select holds");
  assert.equal(readTag(runtimeExpression(value.whenFalse)), "fails", "false comparison must select fails");
}

function checkSwitch(value, expected, scope) {
  assert.ok(ast.isCallExpression(value) && !value.questionDotToken &&
    value.arguments.length === 0, "expected a zero-argument match IIFE");
  const arrow = runtimeExpression(value.expression);
  assert.ok(arrow && ast.isArrowFunction(arrow) && !arrow.modifiers?.length &&
    arrow.parameters.length === 0 && ast.isBlock(arrow.body), "expected a synchronous match block");

  const body = arrow.body.statements;
  assert.equal(body.length, 3, "expected a subject, a switch, and an unmatched-tag throw");
  const subject = constant(body[0]);
  assert.ok(!scope.used.has(subject.name), "match subject shadows a binding");
  if (expected.subject.predicate) {
    checkPredicate(subject.value, expected.subject.predicate, scope.bindings);
  } else {
    assert.deepEqual(readValue(subject.value, scope.bindings), expected.subject.value, "wrong match subject");
  }
  const dispatch = body[1];
  const discriminant = ast.isSwitchStatement(dispatch) && runtimeExpression(dispatch.expression);
  assert.ok(discriminant && ast.isPropertyAccessExpression(discriminant) && !discriminant.questionDotToken &&
    identifier(runtimeExpression(discriminant.expression)) === subject.name &&
    identifier(discriminant.name) === "$tag", "expected the switch to read the matched value's tag");
  assert.ok(ast.isThrowStatement(body[2]), "expected unmatched tags to throw");
  assert.equal(dispatch.caseBlock.clauses.length, expected.arms.size, "case count differs from IR");

  const bindings = new Map(scope.bindings);
  if (expected.subject.value) {
    const alias = expected.subject.value.ref;
    for (const [name, ref] of bindings) {
      if (ref === alias) bindings.delete(name);
    }
    bindings.set(subject.name, alias);
  }
  const used = new Set(scope.used).add(subject.name);
  const seen = new Set();
  for (const clause of dispatch.caseBlock.clauses) {
    assert.ok(ast.isCaseClause(clause) && ast.isStringLiteral(clause.expression), "expected a string case label");
    const tag = clause.expression.text;
    const arm = expected.arms.get(tag);
    assert.ok(arm && !seen.has(tag), `case ${tag} differs from IR`);
    seen.add(tag);
    assert.ok(clause.statements.length === 1 && ast.isBlock(clause.statements[0]), "expected one block per arm");
    checkBlock(clause.statements[0].statements, arm, { bindings, used, contracts: scope.contracts });
  }
}

function checkBlock(statements, expected, scope) {
  const bindings = new Map(scope.bindings);
  const used = new Set(scope.used);
  assert.equal(statements.length, expected.body.length + 1, "block length differs from IR");
  for (const [index, step] of expected.body.entries()) {
    const statement = statements[index];
    if (step.call) {
      assert.deepEqual(readCall(statement, bindings, scope.contracts), step.call, "platform call differs from IR");
    } else {
      const local = constant(statement);
      assert.ok(!used.has(local.name), "local shadows a binding");
      used.add(local.name);
      if (step.arms) {
        checkSwitch(local.value, step, { bindings, used, contracts: scope.contracts });
      } else {
        assert.deepEqual(readValue(local.value, bindings), step.value, "binding initializer differs from IR");
      }
      bindings.set(local.name, step.binding);
    }
  }
  const last = statements[statements.length - 1];
  assert.ok(ast.isReturnStatement(last), "expected a return");
  assert.deepEqual(readValue(last.expression, bindings), expected.result, "returned value differs from IR");
}

function checkFunction(fn, expected) {
  assert.ok(!fn.asteriskToken && fn.modifiers?.length === 1 &&
    fn.modifiers[0].kind === SyntaxKind.ExportKeyword && fn.body, "expected a regular exported function");
  const parameters = [...fn.parameters].map((parameter) => {
    assert.ok(identifier(parameter.name) && !parameter.initializer && !parameter.dotDotDotToken &&
      !parameter.questionToken, "expected a plain parameter");
    return parameter.name.text;
  });
  assert.equal(parameters.length, expected.contracts + expected.parameters.length, "wrong number of parameters");
  const used = new Set(parameters);
  assert.equal(used.size, parameters.length, "duplicate parameter binding");
  const contracts = parameters.slice(0, expected.contracts);
  const bindings = new Map(expected.parameters.map((ref, index) => [parameters[expected.contracts + index], ref]));
  checkBlock(fn.body.statements, expected.block, { bindings, used, contracts });
}

// Parse the generated modules instead of relying on the emitter's whitespace
// or temporary identifiers. TypeScript's API is already part of the target gate.
function namedDeclarations(source, { name, receiver }) {
  if (!receiver) {
    return source.statements.filter((fn) => ast.isFunctionDeclaration(fn) &&
      (fn.name?.text === name || fn.name?.text === `${name}_`));
  }
  return source.statements.flatMap((statement) => {
    if (!ast.isVariableStatement(statement) ||
      !statement.modifiers?.some((modifier) => modifier.kind === SyntaxKind.ExportKeyword)) return [];
    return statement.declarationList.declarations.flatMap((declaration) =>
      ast.isIdentifier(declaration.name) && declaration.name.text === receiver &&
      declaration.initializer && ast.isObjectLiteralExpression(declaration.initializer)
        ? declaration.initializer.properties.filter((member) => ast.isMethodDeclaration(member) &&
          ast.isIdentifier(member.name) && member.name.text === name)
        : []);
  });
}

function checkDeclarations(matches, readGenerated, compare) {
  if (matches.length === 0) return [];
  const paths = [...new Set(matches.map(({ file }) => file))];
  const config = "/tsconfig.json";
  const files = Object.fromEntries(paths.map((file) => [`/${file}`, readGenerated(file)]));
  files[config] = JSON.stringify({ compilerOptions: { noLib: true }, files: Object.keys(files) });
  const api = new API({ cwd: "/", fs: createVirtualFileSystem(files) });
  try {
    const snapshot = api.updateSnapshot({ openProject: config });
    const project = snapshot.getProject(config);
    const modules = new Map(paths.map((file) => {
      const path = `/${file}`;
      assert.equal(project.program.getSyntacticDiagnostics(path).length, 0, `${file}: invalid TypeScript`);
      const source = project.program.getSourceFile(path);
      return [file, source];
    }));
    for (const expected of matches) {
      try {
        const candidates = namedDeclarations(modules.get(expected.file), expected);
        assert.equal(candidates.length, 1, "expected exactly one generated declaration");
        compare(candidates[0], expected);
      } catch (error) {
        throw new Error(`${expected.file}:${expected.name}: ${error.message}`, { cause: error });
      }
    }
    return matches.map(({ name }) => name);
  } finally {
    api.close();
  }
}

export function checkMatches(program, readGenerated) {
  const matches = program.functions.map((fn) => describeMatch(program, fn)).filter(Boolean);
  return checkDeclarations(matches, readGenerated, checkFunction);
}

function treeShape(node, templateContinuations) {
  if (node.kind === SyntaxKind.TemplateMiddle || node.kind === SyntaxKind.TemplateTail) {
    templateContinuations.add(node.getStart());
  }
  const children = [];
  node.forEachChild((child) => { children.push(treeShape(child, templateContinuations)); });
  return [node.kind, children];
}

function tokens(node, templateContinuations) {
  const start = node.getStart();
  const scanner = createScanner(true, undefined, node.getText());
  const result = [];
  for (let kind = scanner.scan(); kind !== SyntaxKind.EndOfFile; kind = scanner.scan()) {
    // After an interpolation, scan from its closing brace to the next
    // interpolation or the end of the string, as the parser did.
    if (templateContinuations.has(start + scanner.getTokenStart())) scanner.reScanTemplateToken(false);
    result.push(scanner.getTokenText());
  }
  return result;
}

export function checkControlFlow(program, readGenerated, required) {
  const matches = referenceMatches("typescript", program, required);
  const references = new Map();
  const declarations = matches.flatMap((match, index) => {
    const file = `__flow_reference_${index}.ts`;
    references.set(file, match.source);
    return [{ ...match, file, isReference: true }, match];
  });
  const expected = new Map();
  checkDeclarations(declarations, (file) => references.get(file) ?? readGenerated(file), (node, match) => {
    // Also check the tree so that a newline that changes a statement through
    // automatic semicolon insertion cannot be mistaken for trivia.
    const templateContinuations = new Set();
    const tree = treeShape(node, templateContinuations);
    const shape = { tree, tokens: tokens(node, templateContinuations) };
    const key = match.irName;
    if (match.isReference) expected.set(key, shape);
    else assert.deepEqual(shape, expected.get(key), "declaration differs from IR");
  });
  return matches.map(({ irName }) => irName);
}
