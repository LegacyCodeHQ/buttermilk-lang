// Tests for buttermilk-ts (notebook: targets/typescript): what it writes from a
// given IR. Running what it writes is `make typescript`, against the reference.

import { test } from "node:test";
import assert from "node:assert/strict";
import { stripTypeScriptTypes } from "node:module";
import { agentFiles, implFile, testRunner, typescript, typescriptFiles } from "./buttermilk-ts.ts";
import { checkControlFlow, checkMatches } from "./match-check.mjs";

const at = { line: 1, column: 1 };
const meters = { name: "Meters", builtin: false, at, stored: "int" };
const exitCode = (n: number) => ({ number: n, type: "ExitCode" });
const plus = { type: "Meters", op: "+" as const, at, primitive: true as const };
const num = (n: number) => ({ number: n, type: "Meters" });
const ref = (name: string, kind: "value" | "local" | "param" = "value", type = "Meters") => ({ ref: name, kind, type });
type MainOver = { at: object; needs: string[]; steps: object[]; exitCode: object } | null;
// A program; `main`, when given, is added to its functions as the entry point it is.
const program = (over: { main?: MainOver; functions?: object[] } & Record<string, unknown>) => {
  const { main = null, functions = [], ...rest } = over;
  const mainFn = main === null ? [] : [{ name: "main", entry: true, at, params: [], result: "ExitCode",
    needs: main.needs, steps: main.steps, returnValue: main.exitCode }];
  return { version: "0.0.0", source: "points.bm", types: [meters], operations: [plus], contracts: [console],
    values: [], functions: [...functions, ...mainFn], ...rest };
};
const console = { name: "Console", operations: [{ name: "print", params: [{ name: "value", type: "any" }], returns: "unit" , promises: [], assumes: [] }] };
const print = (argument: object) => ({ contract: "Console", operation: "print", at, arguments: [argument] });
const lines = (text: string) => text.split("\n");

test("a match step runs only the selected arm and binds its result", async () => {
  const mode = ref("mode", "param", "Mode");
  const text = { part: "text", of: mode, type: "Message" };
  const skipped = { text: "skipped", type: "Message" };
  const out = typescript(program({
    types: [
      { name: "Message", builtin: false, at, stored: "string" },
      { name: "Mode", builtin: false, at, choices: [
        { tag: "enabled", parts: [{ name: "text", type: "Message" }] }, { tag: "disabled", parts: [] },
      ] },
    ],
    operations: [],
    functions: [{
      name: "message", entry: true, at, params: [{ name: "mode", type: "Mode" }],
      result: "Message", needs: ["Console"],
      steps: [{ let: "message", type: "Message", at, match: mode, arms: [
        { tag: "enabled", steps: [{ let: "nested", type: "Message", at, match: mode, arms: [
          { tag: "enabled", steps: [print(text)], result: text },
          { tag: "disabled", steps: [], result: skipped },
        ] }], result: ref("nested", "local", "Message") },
        { tag: "disabled", steps: [], result: skipped },
      ] }],
      returnValue: ref("message", "local", "Message"),
    }],
  }));
  assert.ok(out.includes("const _subject_nested = (_subject_message) as Mode;"));
  assert.ok(out.includes("Console.print(_subject_nested.text);"));
  const generated = await import(`data:text/javascript,${encodeURIComponent(stripTypeScriptTypes(out))}`);
  const calls: unknown[] = [];
  const recorder = { print: (value: unknown) => calls.push(value) };
  assert.equal(generated.message(recorder, { $tag: "disabled" }), "skipped");
  assert.deepEqual(calls, []);
  assert.equal(generated.message(recorder, { $tag: "enabled", text: "ready" }), "ready");
  assert.deepEqual(calls, ["ready"]);
});

test("validates an emitted match against its IR and rejects changed field reads", () => {
  const delivery = ref("delivery", "local", "Delivery");
  const field = (part: string) => ({ part, of: delivery, type: "Message" });
  const ir = program({
    types: [
      { name: "Message", builtin: false, at, stored: "string" },
      { name: "Request", builtin: false, at, parts: [{ name: "delivery", type: "Delivery" }] },
      { name: "Delivery", builtin: false, at, choices: [
        { tag: "immediate", parts: [{ name: "text", type: "Message" }] },
        { tag: "scheduled", parts: [{ name: "note", type: "Message" }, { name: "label", type: "Message" }] },
      ] },
    ],
    operations: [],
    functions: [{
      name: "deliveryText", entry: true, at,
      params: [{ name: "request", type: "Request" }, { name: "fallback", type: "Delivery" }],
      result: "Message", needs: ["Console"],
      steps: [
        { let: "delivery", type: "Delivery", at,
          value: { part: "delivery", of: ref("request", "param", "Request"), type: "Delivery" } },
        { let: "message", type: "Message", at, match: delivery, arms: [
        { tag: "immediate", steps: [], result: field("text") },
        { tag: "scheduled", steps: [print(field("note")), print(field("label"))], result: field("note") },
      ] }], returnValue: ref("message", "local", "Message"),
    }],
  });
  const emitted = typescript(ir);
  assert.deepEqual(checkMatches(ir, () => emitted), ["deliveryText"]);
  const changedBinding = emitted.replace("= request.delivery;", "= fallback;");
  assert.throws(() => checkMatches(ir, () => changedBinding), /binding initializer differs from IR/);
  const changedSubject = emitted.replace("(delivery) as Delivery", "(fallback) as Delivery");
  const changedReturn = emitted.replace("return _subject_message.note;", "return _subject_message.label;");
  const reorderedCalls = emitted.replace(
    "Console.print(_subject_message.note);\n        Console.print(_subject_message.label);",
    "Console.print(_subject_message.label);\n        Console.print(_subject_message.note);",
  );
  assert.throws(() => checkMatches(ir, () => changedSubject), /wrong match subject/);
  for (const changed of [changedReturn, reorderedCalls]) {
    assert.throws(() => checkMatches(ir, () => changed), /differs from IR/);
  }
});

test("validates guard operands and branch results inside a match arm", () => {
  const lease = ref("lease", "param", "Lease");
  const revision = ref("revision", "param", "Meters");
  const current = { part: "id", of: lease, type: "Meters" };
  const rejected = { tag: "reject", parts: [], type: "Decision" };
  const approved = { tag: "approve", parts: [], type: "Decision" };
  const ir = program({
    types: [
      meters,
      { name: "Lease", builtin: false, at, choices: [
        { tag: "absent", parts: [] }, { tag: "held", parts: [{ name: "id", type: "Meters" }] },
      ] },
      { name: "Decision", builtin: false, at, choices: [
        { tag: "reject", parts: [] }, { tag: "approve", parts: [] },
      ] },
    ],
    operations: [],
    functions: [{
      name: "decide", entry: true, at,
      params: [{ name: "lease", type: "Lease" }, { name: "revision", type: "Meters" }],
      result: "Decision", needs: [],
      steps: [{ let: "decision", type: "Decision", at, match: lease, arms: [
        { tag: "absent", steps: [], result: rejected },
        { tag: "held", steps: [{
          let: "guarded", type: "Decision", at,
          match: { compare: "<", left: revision, right: current, type: "BmCondition_" },
          arms: [
            { tag: "holds", steps: [], result: rejected },
            { tag: "fails", steps: [], result: approved },
          ],
        }], result: ref("guarded", "local", "Decision") },
      ] }], returnValue: ref("decision", "local", "Decision"),
    }],
  });
  const emitted = typescript(ir);
  assert.deepEqual(checkMatches(ir, () => emitted), ["decide"]);

  const swapOperands = emitted.replace("(revision) < (_subject_decision.id)", "(_subject_decision.id) < (revision)");
  const wrongBinding = emitted.replace("(_subject_decision.id)", "(lease.id)");
  const wrongBranch = emitted.replace('return { $tag: "approve" };', 'return { $tag: "reject" };');
  const wrongConditionTag = emitted.replace('? { $tag: "holds" }', '? { $tag: "fails" }');
  assert.throws(() => checkMatches(ir, () => swapOperands), /left comparison operand differs from IR/);
  assert.throws(() => checkMatches(ir, () => wrongBinding), /right comparison operand differs from IR/);
  assert.throws(() => checkMatches(ir, () => wrongBranch), /returned value differs from IR/);
  assert.throws(() => checkMatches(ir, () => wrongConditionTag), /true comparison must select holds/);
});

test("checks the seed, update, and result of an emitted list fold", () => {
  const ir = program({
    types: [meters, { name: "Items", builtin: false, at, list: "Meters", nonEmpty: false }],
    operations: [],
    functions: [{
      name: "lastItem", entry: false, at,
      params: [{ name: "items", type: "Items" }, { name: "seed", type: "Meters" }],
      result: "Meters", needs: [],
      steps: [{
        let: "folded", type: "Meters", at, for: ref("items", "param", "Items"),
        item: "item", itemType: "Meters", accumulator: "previous", initial: ref("seed", "param"),
        steps: [], result: ref("item", "local"),
      }],
      returnValue: ref("folded", "local"),
    }],
  });
  const emitted = typescript(ir);
  const check = (source: string) => checkControlFlow(ir, () => source, ["fold:lastItem"]);
  assert.deepEqual(check(emitted), ["lastItem"]);
  for (const changed of [
    emitted.replace("let _state_folded: Meters = seed;", "let _state_folded: Meters = 0 as Meters;"),
    emitted.replace("_state_folded = item;", "_state_folded = previous;"),
    emitted.replace("return _state_folded;", "return\n    _state_folded;"),
  ]) {
    assert.throws(() => check(changed), /declaration differs from IR/);
  }
});

test("checks the platform call before the update in a generated fold", () => {
  const ir = program({
    types: [meters, { name: "Items", builtin: false, at, list: "Meters", nonEmpty: false }],
    operations: [],
    functions: [{
      name: "traceItems", entry: true, at,
      params: [{ name: "items", type: "Items" }, { name: "seed", type: "Meters" }],
      result: "Meters", needs: ["Console"],
      steps: [{
        let: "folded", type: "Meters", at, for: ref("items", "param", "Items"),
        item: "item", itemType: "Meters", accumulator: "previous", initial: ref("seed", "param"),
        steps: [print(ref("item", "local"))], result: ref("item", "local"),
      }],
      returnValue: ref("folded", "local"),
    }],
  });
  const emitted = typescript(ir);
  const check = (source: string) => checkControlFlow(ir, () => source, ["fold:traceItems"]);
  assert.deepEqual(check(emitted), ["traceItems"]);
  const call = "Console.print(item);";
  const update = "_state_folded = item;";
  for (const changed of [
    emitted.replace(call, "Console.print(previous);"),
    emitted.replace(call, ""),
    emitted.replace(call, `${call} ${call}`),
    emitted.replace(call, "").replace(update, `${update} ${call}`),
  ]) {
    assert.throws(() => check(changed), /declaration differs from IR/);
  }
});

test("a whole program: its type, operation, values and main", () => {
  const out = typescript(program({
    values: [
      { name: "a", type: "Meters", at, value: num(3) },
      { name: "b", type: "Meters", at, value: { call: "+", kind: "primitive", type: "Meters", left: ref("a"), right: num(4) } },
    ],
    main: { at, needs: ["Console"], steps: [print(ref("b"))], exitCode: exitCode(2) },
  }));
  assert.ok(out.startsWith("// Generated by buttermilk-ts from points.bm. Rewritten on every run: do not edit.\n\n" +
    "export type Meters = number & { readonly __type: \"Meters\" };\n\n"));
  assert.ok(!out.includes("import "));
  assert.ok(out.includes("export interface Console {\n  print(value: unknown): void;\n}"));
  assert.ok(out.includes("export function plusMeters(a: Meters, b: Meters): Meters { return (a + b) as Meters; }"));
  assert.ok(out.includes("export const a: Meters = 3 as Meters;\nexport const b: Meters = plusMeters(a, 4 as Meters);"));
  assert.ok(out.includes("export function main(Console: Console): ExitCode {\n  Console.print(b);\n  return 2 as ExitCode;\n}"));
  assert.ok(out.includes("export function show(v: unknown): string {"));
});

test("primitive int addition emits the modeled expression and preserves in-range endpoints", async () => {
  const output = typescript(program({}));
  assert.ok(output.includes(
    "export function plusMeters(a: Meters, b: Meters): Meters { return (a + b) as Meters; }",
  ));
  const generated = await import(`data:text/javascript,${encodeURIComponent(stripTypeScriptTypes(output))}`);
  assert.equal(generated.plusMeters(2_147_483_646, 1), 2_147_483_647);
  assert.equal(generated.plusMeters(-2_147_483_647, -1), -2_147_483_648);
  assert.equal(generated.plusMeters(2_147_483_647, -2_147_483_647), 0);
});

test("main with no needs takes nothing", () => {
  const out = lines(typescript(program({ main: { at, needs: [], steps: [], exitCode: exitCode(0) } })));
  assert.ok(out.includes("export function main(): ExitCode {"));
});

test("parts, choices and a defined operation", () => {
  const point = { name: "Point", builtin: false, at, parts: [{ name: "x", type: "Meters" }, { name: "y", type: "Meters" }] };
  const light = { name: "Light", builtin: false, at, choices: [{ tag: "on", parts: [] }, { tag: "off", parts: [] }] };
  const field = (name: string, value: object) => ({ name, value });
  const pointPlus = {
    type: "Point", op: "+", at, left: "p", right: "q",
    body: { parts: [
      field("x", { call: "+", kind: "primitive", type: "Meters", left: { part: "x", of: ref("p", "param", "Point"), type: "Meters" }, right: { part: "x", of: ref("q", "param", "Point"), type: "Meters" } }),
      field("y", { part: "y", of: ref("q", "param", "Point"), type: "Meters" }),
    ], type: "Point" },
  };
  const out = lines(typescript(program({
    types: [meters, point, light], operations: [plus, pointPlus],
    values: [{ name: "l", type: "Light", at, value: { tag: "on", parts: [], type: "Light" } }],
    main: { at, needs: [], steps: [], exitCode: exitCode(0) },
  })));
  assert.ok(out.includes("export type Point = { readonly x: Meters; readonly y: Meters };"));
  assert.ok(out.includes("export type Light ="));
  assert.ok(out.includes('  | { readonly $tag: "on" }'));
  assert.ok(out.includes('  | { readonly $tag: "off" };'));
  assert.ok(out.includes("export function plusPoint(p: Point, q: Point): Point {"));
  assert.ok(out.includes("  return { x: plusMeters(p.x, q.x), y: q.y };"));
  assert.ok(out.includes('export const l: Light = { $tag: "on" };'));
});

test("a reserved word gets `_`, but not as a part's name or a value's name", () => {
  const box = { name: "Box", builtin: false, at, parts: [{ name: "new", type: "Meters" }] };
  const out = lines(typescript(program({
    types: [meters, box],
    values: [
      { name: "new", type: "Meters", at, value: num(1) },
      { name: "box", type: "Box", at, value: { parts: [{ name: "new", value: ref("new") }], type: "Box" } },
    ],
    main: { at, needs: ["Console"], exitCode: exitCode(0), steps: [
      { let: "class", type: "Meters", at, value: { part: "new", of: ref("box", "value", "Box"), type: "Meters" } },
      print(ref("class", "local")),
    ] },
  })));
  assert.ok(out.includes("export const new_: Meters = 1 as Meters;"));
  assert.ok(out.includes("export const box: Box = { new: new_ };"));
  assert.ok(out.includes("  const class_: Meters = box.new;"));
  assert.ok(out.includes("  Console.print(class_);"));
});

test("a negative number, and an exit code from one of main's values", () => {
  const out = lines(typescript(program({
    types: [meters, { name: "ExitCode", builtin: true, at: null, stored: "int" }],
    values: [{ name: "a", type: "Meters", at, value: num(-5) }],
    main: { at, needs: [], exitCode: ref("code", "local", "ExitCode"), steps: [
      { let: "code", type: "ExitCode", at, value: exitCode(3) },
    ] },
  })));
  assert.ok(out.includes("export type ExitCode = number & { readonly __type: \"ExitCode\" };"));
  assert.ok(out.includes("export const a: Meters = -5 as Meters;"));
  assert.ok(out.includes("  const code: ExitCode = 3 as ExitCode;"));
  assert.ok(out.includes("  return code;"));
});

test("a parameter named `_` gets a name of its own, as TypeScript allows each once", () => {
  const point = { name: "Point", builtin: false, at, parts: [{ name: "x", type: "Meters" }] };
  const out = typescript(program({
    types: [meters, point],
    operations: [{ type: "Point", op: "+", at, left: "_", right: "_", body: { parts: [{ name: "x", value: num(1) }], type: "Point" } }],
    main: { at, needs: [], steps: [], exitCode: exitCode(0) },
  }));
  assert.ok(out.includes("export function plusPoint(_left: Point, _right: Point): Point {"));
});

test("a contract with several parameters, or none, and its implementation's file", () => {
  const log = { name: "Log", operations: [
    { name: "write", params: [{ name: "size", type: "Meters" }, { name: "new", type: "any" }], returns: "unit" , promises: [], assumes: [] },
    { name: "flush", params: [], returns: "unit" , promises: [], assumes: [] },
  ] };
  const out = lines(typescript(program({
    types: [meters, { name: "LogImpl", builtin: false, at, stored: "int" }],
    contracts: [log],
    values: [{ name: "a", type: "Meters", at, value: num(1) }],
    main: { at, needs: ["Log"], exitCode: exitCode(0), steps: [
      { contract: "Log", operation: "write", at, arguments: [ref("a"), ref("a")] },
      { contract: "Log", operation: "flush", at, arguments: [] },
    ] },
  })));
  assert.ok(out.includes("export interface Log {"));
  assert.ok(out.includes("  write(size: Meters, new_: unknown): void;"));
  assert.ok(out.includes("  flush(): void;"));
  assert.ok(out.includes('export type LogImpl_ = number & { readonly __type: "LogImpl" };'));
  assert.ok(out.includes("  Log.write(a, a);"));
  assert.ok(out.includes("  Log.flush();"));

  assert.equal(implFile("FileStore"), "file-store-impl.ts");
});

test("text: a branded string, a literal in JSON's escapes, and show's quotes", () => {
  const body = { name: "Body", builtin: false, at, stored: "string" };
  const out = lines(typescript(program({
    types: [body],
    values: [{ name: "a", type: "Body", at, value: { text: "say \"hi\"\n", type: "Body" } }],
    main: { at, needs: [], steps: [], exitCode: exitCode(0) },
  })));
  assert.ok(out.includes('export type Body = string & { readonly __type: "Body" };'));
  assert.ok(out.includes('export const a: Body = "say \\"hi\\"\\n" as Body;'));
  assert.ok(out.some((l) => l.includes('if (typeof v === "string")')));
});

test("a function is a function, and a call calls it", () => {
  const out = lines(typescript(program({
    functions: [{ name: "twice", entry: false, at, params: [{ name: "length", type: "Meters" }], result: "Meters",
      needs: [], steps: [{ let: "new", type: "Meters", at, value: ref("length", "param") }],
      returnValue: { call: "+", kind: "primitive", type: "Meters", left: ref("new", "local"), right: ref("length", "param") } }],
    values: [{ name: "a", type: "Meters", at, value: { apply: "twice", arguments: [num(2)], type: "Meters" } }],
    main: { at, needs: [], steps: [], exitCode: exitCode(0) },
  })));
  assert.ok(out.includes("export function twice(length: Meters): Meters {"));
  assert.ok(out.includes("  const new_: Meters = length;"));
  assert.ok(out.includes("  return plusMeters(new_, length);"));
  assert.ok(out.includes("export const a: Meters = twice(2 as Meters);"));
});

test("tests/run.ts records each test's call, its contracts' calls and what it returns", () => {
  const request = { name: "Request", builtin: false, at, parts: [{ name: "size", type: "Meters" }], platform: "in" };
  const handle = { name: "handle", entry: true, at, params: [{ name: "request", type: "Request" }],
    result: "Meters", needs: ["Console"], steps: [print(ref("request", "param"))],
    returnValue: { part: "size", of: ref("request", "param", "Request"), type: "Meters" } };
  const p = { ...program({ types: [meters, request], functions: [handle],
    main: { at, needs: ["Console"], steps: [print(num(1))], exitCode: exitCode(0) } }),
    tests: [{ name: "small", at, steps: [{ let: "r", type: "Request", at, value: { parts: [{ name: "size", value: num(2) }], type: "Request" } }],
      call: { apply: "handle", arguments: [ref("r", "local", "Request")], type: "Meters" } }] };
  const out = testRunner(p);
  assert.ok(out.includes('import * as generated from "../generated/index.ts";'));
  assert.ok(out.includes("class ConsoleRecorder implements generated.Console {\n"));
  assert.ok(out.includes("  print(value: unknown): void {\n    const call = `Console.print(${trace(value, \"any\", false)})`;\n" +
    "    console.log(`  ${call}`);\n  }"));
  assert.ok(out.includes('  "small"(answers: Map<string, unknown>): [generated.Request] {\n    const r: generated.Request = { size: 2 as generated.Meters };\n' +
    "    return [r];\n  },"));
  assert.ok(!out.includes("generated.main("));
  assert.ok(out.includes('record("small", "handle", ["Request"], "Meters", tests["small"], (answers: Map<string, unknown>, request: generated.Request) => ' +
    "generated.handle(new ConsoleRecorder(answers), request));"));
  assert.ok(!out.includes("process"));
});

test("agent/ gets main filled in but for its conversions, and a placeholder for each contract and other entry point", () => {
  const request = { name: "Request", builtin: false, at, parts: [{ name: "size", type: "Meters" }], platform: "in" };
  const reply = { name: "Reply", builtin: false, at, parts: [{ name: "size", type: "Meters" }], platform: "out" };
  const handle = { name: "handle", entry: true, at: { line: 7, column: 10 }, params: [{ name: "request", type: "Request" }],
    result: "Reply", needs: [], steps: [], returnValue: { parts: [{ name: "size", value: { part: "size", of: ref("request", "param", "Request"), type: "Meters" } }], type: "Reply" } };
  const p = program({ types: [meters, request, reply], functions: [handle],
    main: { at, needs: ["Console"], steps: [print(num(1))], exitCode: exitCode(0) } });
  const files = agentFiles(p);
  assert.deepEqual([...files.keys()], ["console-impl.ts", "handle.ts", "main.ts"]);
  const main = files.get("main.ts") ?? "";
  assert.ok(main.startsWith("// Written by buttermilk-ts from points.bm, once: yours from now on.\n"));
  assert.ok(main.includes('import { main, type ExitCode } from "../generated/index.ts";'));
  assert.ok(main.includes('import { ConsoleImpl } from "./console-impl.ts";'));
  assert.ok(main.includes("export function fromExitCode(exitCode: ExitCode): number {"));
  assert.ok(main.endsWith("process.exitCode = fromExitCode(main(new ConsoleImpl()));\n"));
  const impl = files.get("console-impl.ts") ?? "";
  assert.ok(impl.includes('import type { Console } from "../generated/index.ts";'));
  assert.ok(impl.includes('    throw new Error("Console.print is not written yet");'));
  const entry = files.get("handle.ts") ?? "";
  assert.ok(entry.includes("(points.bm, line 7)"));
  assert.ok(entry.includes('import { handle, type Request, type Reply } from "../generated/index.ts";'));
  assert.ok(entry.includes("export function toRequest(incoming: unknown): Request {"));
  assert.ok(entry.includes("export function fromReply(reply: Reply): unknown {"));
  assert.ok(typescript(p).includes("export function handle(request: Request): Reply {"));
});

test("an IR version it does not know is refused", () => {
  assert.throws(() => typescript(program({ version: "1" })), /IR version "1" is not one buttermilk-ts reads/);
});


test("a list length is checked inside a host choice before a typed count runs", async () => {
  const out = typescript(program({
    operations: [],
    types: [
      { name: "Answer", builtin: false, at, stored: "string" },
      { name: "Answers", builtin: false, at, list: "Answer", nonEmpty: false, limits: { from: "0", until: "8" } },
      { name: "Draft", builtin: false, at, choices: [{ tag: "answering", parts: [{ name: "responses", type: "Answers" }] }] },
      { name: "AnswerCount", builtin: false, at, stored: "long", limits: { from: "0", until: "8" } },
    ],
    functions: [{
      name: "countAnswers", entry: true, at, params: [{ name: "draft", type: "Draft" }], result: "AnswerCount",
      needs: [], steps: [],
      returnValue: {
        part: "#list length", type: "AnswerCount",
        of: { part: "responses", type: "Answers", of: ref("draft", "param", "Draft") },
      },
    }],
  }));
  const generated = await import(`data:text/javascript,${encodeURIComponent(stripTypeScriptTypes(out))}`);
  const draft = (length: number) => ({ $tag: "answering", responses: Array.from({ length }, () => "a") });
  assert.equal(generated.countAnswers(draft(0)), 0n);
  assert.equal(generated.countAnswers(draft(7)), 7n);
  assert.throws(() => generated.countAnswers(draft(8)), {
    name: "BoundaryError", message: "countAnswers: draft.responses: length 8 is outside Answers's range 0..<8",
  });
});

test("a value the platform hands in is checked against its type's range where it comes in", async () => {
  const out = typescript(program({
    types: [
      { name: "Minute", builtin: false, at, stored: "int", limits: { from: "0", until: "60" } },
      { name: "Offset", builtin: false, at, stored: "long", limits: { from: "-10", until: "10" } },
      { name: "Now", builtin: false, at, platform: "in", parts: [
        { name: "minute", type: "Minute" }, { name: "offset", type: "Offset" },
      ] },
    ],
    operations: [],
    contracts: [{ name: "Store", operations: [{ name: "previous", params: [], returns: "Minute" , promises: [], assumes: [] }] }],
    functions: [{
      name: "half", entry: true, at, params: [{ name: "now", type: "Now" }], result: "Minute", needs: ["Store"],
      steps: [{ let: "before", type: "Minute", at, contract: "Store", operation: "previous", arguments: [] }],
      returnValue: ref("before", "local", "Minute"),
    }],
  }));
  assert.ok(out.includes('$checkNow(now, "half: now");'));
  assert.ok(out.includes('$checkMinute(before, "Store.previous");'));
  const generated = await import(`data:text/javascript,${encodeURIComponent(stripTypeScriptTypes(out))}`);
  const store = (answer: number) => ({ previous: () => answer });
  assert.equal(generated.half(store(45), { minute: 0, offset: -10n }), 45);
  assert.equal(generated.half(store(59), { minute: 59, offset: 9n }), 59);
  const rejects = (run: () => unknown, message: string) =>
    assert.throws(run, (e: Error) => e.name === "BoundaryError" && e.message === message);
  rejects(() => generated.half(store(45), { minute: 60, offset: 0n }), "half: now.minute: 60 is outside Minute's range 0..<60");
  rejects(() => generated.half(store(45), { minute: -1, offset: 0n }), "half: now.minute: -1 is outside Minute's range 0..<60");
  rejects(() => generated.half(store(45), { minute: 5, offset: 10n }), "half: now.offset: 10 is outside Offset's range -10..<10");
  rejects(() => generated.half(store(75), { minute: 5, offset: 0n }), "Store.previous: 75 is outside Minute's range 0..<60");
});

test("a program without a range writes no checks", () => {
  const out = typescript(program({ main: { at, needs: [], steps: [], exitCode: exitCode(0) },
    types: [meters, { name: "ExitCode", builtin: false, at, platform: "out", stored: "int" }] }));
  assert.ok(!out.includes("BoundaryError"));
  assert.ok(!out.includes("$check"));
});

test("a library can refer to a closure dispatcher and capture type in its caller", () => {
  const generatedAt = { line: 0, column: 0 };
  const files = typescriptFiles(program({
    files: [{ name: "library" }, { name: "caller" }],
    types: [
      { name: "Predicate", builtin: false, file: "library", at, parts: [{ name: "capture", type: "Selection" }] },
      { name: "Selection", builtin: false, file: "caller", at, stored: "string" },
      { name: "PredicateResult", builtin: false, file: "caller", at: generatedAt, stored: "int" },
    ],
    operations: [],
    contracts: [],
    functions: [
      { name: "testPredicate", entry: false, file: "library", at, params: [{ name: "predicate", type: "Predicate" }],
        result: "PredicateResult", needs: [], steps: [], returnValue: {
          apply: "applyPredicate", arguments: [ref("predicate", "param", "Predicate")], type: "PredicateResult",
        } },
      { name: "applyPredicate", entry: false, file: "caller", at: generatedAt,
        params: [{ name: "predicate", type: "Predicate" }], result: "PredicateResult", needs: [], steps: [],
        returnValue: { number: 1, type: "PredicateResult" },
      },
    ],
  }));
  assert.ok(files.get("library.ts")!.includes(
    'import { type Selection, type PredicateResult, applyPredicate } from "./caller.ts";'));
  assert.equal(files.get("index.ts")!.split("\n").find((line) => line.startsWith("export")),
    'export * from "./caller.ts";');
});
