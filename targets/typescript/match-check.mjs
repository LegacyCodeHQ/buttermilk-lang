// Translation validation for standalone functions that return one simple match.
// Derive the expected observation from IR, independently of the emitter.
import assert from "node:assert/strict";
import { API } from "typescript/unstable/sync";
import { NodeFlags, SyntaxKind } from "typescript/unstable/ast";
import * as ast from "typescript/unstable/ast/is";
import { createVirtualFileSystem } from "typescript/unstable/fs";

function describeMatch(program, fn) {
  if (fn.method || fn.steps.length !== 1 || (!fn.entry && fn.needs.length > 0)) return;
  const [step] = fn.steps;
  const subject = step.match;
  if (subject?.kind !== "param" || fn.returnValue.kind !== "local" ||
      fn.returnValue.ref !== step.let || fn.returnValue.type !== step.type) return;
  const subjectIndex = fn.params.findIndex((param) => param.name === subject.ref && param.type === subject.type);
  if (subjectIndex === -1) return;
  const choices = program.types.find((type) => type.name === subject.type)?.choices;
  if (!choices || choices.length !== step.arms.length) return;
  const fieldOf = (expr, choice) => {
    if (expr.of?.kind !== "param" || expr.of.ref !== subject.ref || expr.of.type !== subject.type) return;
    return choice.parts.find((field) => field.name === expr.part && field.type === expr.type)?.name;
  };

  const arms = new Map();
  for (const arm of step.arms) {
    const choice = choices.find((candidate) => candidate.tag === arm.tag);
    if (!choice || arms.has(arm.tag)) return;
    const calls = [];
    for (const call of arm.steps) {
      const contract = fn.needs.indexOf(call.contract);
      const operation = program.contracts.find((candidate) => candidate.name === call.contract)
        ?.operations.find((candidate) => candidate.name === call.operation);
      if (contract === -1 || operation?.returns !== "unit" || (call.let && call.let !== "_")) return;
      const fields = call.arguments.map((argument) => fieldOf(argument, choice));
      if (fields.includes(undefined)) return;
      calls.push({ contract, operation: call.operation, fields });
    }
    const field = fieldOf(arm.result, choice);
    const tag = arm.result.parts?.length === 0 ? arm.result.tag : undefined;
    if (!field && !tag) return;
    arms.set(arm.tag, { calls, result: field ? { field } : { tag } });
  }

  const file = fn.file ? fn.file.replaceAll(".", "_") : "builtin";
  return { name: fn.name, file: program.files?.length ? `${file}.ts` : "index.ts",
    parameterCount: fn.params.length + fn.needs.length, subjectIndex: subjectIndex + fn.needs.length, arms };
}

function runtimeExpression(node) {
  while (node && (ast.isParenthesizedExpression(node) || ast.isAsExpression(node))) node = node.expression;
  return node;
}

function identifier(node) {
  if (node && ast.isIdentifier(node)) return node.text;
}

function property(node, receiver) {
  node = runtimeExpression(node);
  if (node && ast.isPropertyAccessExpression(node) && !node.questionDotToken &&
      identifier(runtimeExpression(node.expression)) === receiver) return identifier(node.name);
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

function readReturn(statement, subject) {
  assert.ok(statement && ast.isReturnStatement(statement), "expected an arm return");
  const value = runtimeExpression(statement.expression);
  const field = property(value, subject);
  if (field) return { field };
  assert.ok(value && ast.isObjectLiteralExpression(value), "expected a field or returned tag");
  assert.equal(value.properties.length, 1, "expected only the return tag");
  const tag = value.properties[0];
  assert.ok(ast.isPropertyAssignment(tag) && identifier(tag.name) === "$tag" &&
    ast.isStringLiteral(tag.initializer), "expected a string return tag");
  return { tag: tag.initializer.text };
}

function readCall(statement, subject, parameters) {
  assert.ok(ast.isExpressionStatement(statement), "expected a platform call");
  const call = runtimeExpression(statement.expression);
  assert.ok(call && ast.isCallExpression(call) && !call.questionDotToken, "expected a direct platform call");
  const callee = runtimeExpression(call.expression);
  assert.ok(callee && ast.isPropertyAccessExpression(callee) && !callee.questionDotToken,
    "expected a contract method");
  const receiver = identifier(runtimeExpression(callee.expression));
  const fields = [...call.arguments].map((argument) => property(argument, subject));
  assert.ok(fields.every(Boolean), "expected fields of the matched value as arguments");
  return { contract: parameters.indexOf(receiver), operation: identifier(callee.name), fields };
}

function checkFunction(fn, expected) {
  assert.ok(!fn.asteriskToken && fn.modifiers?.length === 1 &&
    fn.modifiers[0].kind === SyntaxKind.ExportKeyword && fn.body, "expected a regular exported function");
  const parameters = [...fn.parameters].map((parameter) => {
    assert.ok(identifier(parameter.name) && !parameter.initializer && !parameter.dotDotDotToken &&
      !parameter.questionToken, "expected a plain parameter");
    return parameter.name.text;
  });
  assert.equal(parameters.length, expected.parameterCount, "wrong number of parameters");
  assert.equal(new Set(parameters).size, parameters.length, "duplicate parameter binding");

  const outer = fn.body.statements;
  assert.equal(outer.length, 2, "expected a match followed by its return");
  const result = constant(outer[0]);
  const final = outer[1];
  assert.ok(ast.isReturnStatement(final) && identifier(runtimeExpression(final.expression)) === result.name,
    "expected the function to return the match result");
  assert.ok(!parameters.includes(result.name), "match result shadows a parameter");

  assert.ok(ast.isCallExpression(result.value) && !result.value.questionDotToken &&
    result.value.arguments.length === 0, "expected a zero-argument match IIFE");
  const arrow = runtimeExpression(result.value.expression);
  assert.ok(arrow && ast.isArrowFunction(arrow) && !arrow.modifiers?.length &&
    arrow.parameters.length === 0 && ast.isBlock(arrow.body), "expected a synchronous match block");

  const body = arrow.body.statements;
  assert.equal(body.length, 3, "expected a subject, a switch, and an unmatched-tag throw");
  const subject = constant(body[0]);
  assert.ok(!parameters.includes(subject.name) && subject.name !== result.name, "match subject shadows a binding");
  assert.equal(identifier(subject.value), parameters[expected.subjectIndex], "wrong match subject");
  const dispatch = body[1];
  assert.ok(ast.isSwitchStatement(dispatch) && property(dispatch.expression, subject.name) === "$tag",
    "expected the switch to read the matched value's tag");
  assert.ok(ast.isThrowStatement(body[2]), "expected unmatched tags to throw");
  const arms = new Map();
  for (const clause of dispatch.caseBlock.clauses) {
    assert.ok(ast.isCaseClause(clause) && ast.isStringLiteral(clause.expression), "expected a string case label");
    const tag = clause.expression.text;
    assert.ok(!arms.has(tag), `duplicate case ${tag}`);
    assert.ok(clause.statements.length === 1 && ast.isBlock(clause.statements[0]), "expected one block per arm");
    const statements = [...clause.statements[0].statements];
    const result = readReturn(statements.pop(), subject.name);
    const calls = statements.map((statement) => readCall(statement, subject.name, parameters));
    arms.set(tag, { calls, result });
  }
  assert.deepEqual(arms, expected.arms, "case labels, calls or returned values differ from IR");
}

// Parse the generated modules instead of relying on the emitter's whitespace
// or temporary identifiers. TypeScript's API is already part of the target gate.
export function checkSimpleMatches(program, readGenerated) {
  const matches = program.functions.map((fn) => describeMatch(program, fn)).filter(Boolean);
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
      return [file, [...source.statements].filter(ast.isFunctionDeclaration)];
    }));
    for (const expected of matches) {
      try {
        const candidates = modules.get(expected.file).filter((fn) =>
          fn.name?.text === expected.name || fn.name?.text === `${expected.name}_`);
        assert.equal(candidates.length, 1, "expected exactly one generated function");
        checkFunction(candidates[0], expected);
      } catch (error) {
        throw new Error(`${expected.file}:${expected.name}: ${error.message}`, { cause: error });
      }
    }
    return matches.map(({ name }) => name);
  } finally {
    api.close();
  }
}
