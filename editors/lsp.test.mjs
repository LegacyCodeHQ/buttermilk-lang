// `buttermilk lsp` as an editor sees it, through the VS Code extension's client:
// the Language Server Protocol over standard input and output (notebook:
// reference/editors). Each feature is asked about one document and its answer
// compared, positions as the protocol counts them: lines from 0, columns in UTF-16
// code units.

import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { after, before, test } from "node:test";

const { start } = createRequire(import.meta.url)("./vscode/src/lsp.cjs");

const executable = process.env.BUTTERMILK_TEST_EXECUTABLE ??
  join(import.meta.dirname, "..", "lean", ".lake", "build", "bin", process.platform === "win32" ? "buttermilk.exe" : "buttermilk");
const uri = "file:///example.bm";

/** A client for one server, the extension's own (editors/vscode/src/lsp.cjs):
 * requests with answers, and the notifications sent. */
function client() {
  const listeners = [];
  const seen = [];
  const server = start(executable, {
    onNotification: (method, params) => {
      seen.push({ method, params });
      for (const listen of listeners.splice(0)) listen({ method, params });
    },
  });
  /** The first diagnostics for a document sent after `mark`, waiting for them. */
  const diagnosticsAfter = async (mark, uri) => {
    for (;;) {
      const found = seen.slice(mark).find((n) => n.params.uri === uri);
      if (found) return found.params.diagnostics;
      await new Promise((resolve) => listeners.push(resolve));
    }
  };
  return {
    request: server.request,
    notify: server.notify,
    nextNotification: () => new Promise((resolve) => listeners.push(resolve)),
    mark: () => seen.length,
    diagnosticsAfter,
    stop: server.stop,
  };
}

const text = [
  "type Meters: int",
  "type Point: (x: Meters, y: Meters)",
  "let total: Meters = 3",
  "let é: Point = (x = total, y = total)",
  "entry fn main(): ExitCode needs { Console } {",
  "  Console.print(total)",
  "  return 0",
  "}",
  "",
  "platform Console {",
  "  fn print(value: any): unit",
  "}",
  "",
  "platform Process {",
  "  out type ExitCode: int",
  "}",
  "",
].join("\n");

let lsp;
const at = (line, character) => ({ textDocument: { uri }, position: { line, character } });
const where = (range) => [range.start.line, range.start.character, range.end.character];

before(async () => {
  lsp = client();
  const init = await lsp.request("initialize", { capabilities: {} });
  assert.equal(init.result.serverInfo.name, "buttermilk");
  lsp.notify("initialized", {});
});
after(() => lsp.stop());

test("opening a document sends its errors", async () => {
  const sent = lsp.nextNotification();
  lsp.notify("textDocument/didOpen", { textDocument: { uri, languageId: "buttermilk", version: 1, text } });
  const { method, params } = await sent;
  assert.equal(method, "textDocument/publishDiagnostics");
  // `é` is not an ASCII letter or digit (V1): one character, at line 3, column 4.
  // Then what nothing uses: the parts nothing reads (U3), and the value (U4).
  assert.deepEqual(params.diagnostics.map((d) => [d.code, ...where(d.range)]),
    [["V1", 3, 4, 5], ["U3", 1, 13, 14], ["U3", 1, 24, 25], ["U4", 3, 4, 5]]);
});

test("highlight gives the declaration and every use", async () => {
  const { result } = await lsp.request("textDocument/documentHighlight", at(5, 17));
  assert.deepEqual(result.map((h) => where(h.range)), [[2, 4, 9], [3, 20, 25], [3, 31, 36], [5, 16, 21]]);
});

test("definition goes to the declaration, through a part's name too", async () => {
  const value = await lsp.request("textDocument/definition", at(3, 31));
  assert.deepEqual(where(value.result.range), [2, 4, 9]);
  const part = await lsp.request("textDocument/definition", at(3, 16));
  assert.deepEqual(where(part.result.range), [1, 13, 14]);
});

test("type definition goes to the type of the value", async () => {
  const value = await lsp.request("textDocument/typeDefinition", at(5, 18));
  assert.deepEqual(where(value.result.range), [0, 5, 11]);
  const number = await lsp.request("textDocument/typeDefinition", at(6, 9));
  assert.deepEqual(where(number.result.range), [14, 11, 19]);
  const three = await lsp.request("textDocument/typeDefinition", at(2, 20));
  assert.deepEqual(where(three.result.range), [0, 5, 11]);
});

test("references leave out the declaration when asked to", async () => {
  const { result } = await lsp.request("textDocument/references", {
    ...at(0, 6),
    context: { includeDeclaration: false },
  });
  assert.deepEqual(result.map((l) => where(l.range)), [[1, 16, 22], [1, 27, 33], [2, 11, 17]]);
});

test("rename changes the declaration and every use", async () => {
  const { result } = await lsp.request("textDocument/rename", { ...at(2, 6), newName: "sum" });
  assert.deepEqual(result.changes[uri].map((e) => [...where(e.range), e.newText]), [
    [2, 4, 9, "sum"],
    [3, 20, 25, "sum"],
    [3, 31, 36, "sum"],
    [5, 16, 21, "sum"],
  ]);
});

test("hover shows a value's type and the line that declares it", async () => {
  const { result } = await lsp.request("textDocument/hover", at(5, 18));
  assert.equal(result.contents.value, "```buttermilk\ntotal: Meters\nlet total: Meters = 3\n```");
});

test("hover shows the type a number has where it is written", async () => {
  const { result } = await lsp.request("textDocument/hover", at(6, 9));
  assert.equal(result.contents.value, "```buttermilk\n0: ExitCode\n```");
});

test("hover says what a primitive is", async () => {
  const { result } = await lsp.request("textDocument/hover", at(0, 14));
  assert.match(result.contents.value, /^`int`: a primitive/);
});

test("hover on a call's operation shows its line in the platform", async () => {
  const { result } = await lsp.request("textDocument/hover", at(5, 11));
  assert.equal(result.contents.value, "```buttermilk\nfn print(value: any): unit\n```");
});

test("a platform highlights its need, its calls and its declaration", async () => {
  const highlight = await lsp.request("textDocument/documentHighlight", at(5, 3));
  assert.deepEqual(highlight.result.map((h) => where(h.range)), [[4, 34, 41], [5, 2, 9], [9, 9, 16]]);
  const definition = await lsp.request("textDocument/definition", at(5, 3));
  assert.deepEqual(where(definition.result.range), [9, 9, 16]);
});

test("inlay hints name a call's parameter and the type of a bare value", async () => {
  const { result } = await lsp.request("textDocument/inlayHint", {
    textDocument: { uri },
    range: { start: { line: 0, character: 0 }, end: { line: 20, character: 0 } },
  });
  assert.deepEqual(result.map((h) => [h.position.line, h.position.character, h.label, h.kind]), [
    [5, 16, "value:", 2],
    [6, 10, ": ExitCode", 1],
  ]);
});

test("a primitive has no line to go to and is not renamed", async () => {
  const primitive = await lsp.request("textDocument/definition", at(0, 14));
  assert.equal(primitive.result, null);
  const rename = await lsp.request("textDocument/rename", { ...at(0, 14), newName: "whole" });
  assert.equal(rename.result, null);
});

test("a platform type is the program's own: its uses go to its line", async () => {
  const definition = await lsp.request("textDocument/definition", at(4, 19));
  assert.deepEqual(where(definition.result.range), [14, 11, 19]);
});

test("formatting gives the layout, and a changed document its new errors", async () => {
  const sent = lsp.nextNotification();
  lsp.notify("textDocument/didChange", {
    textDocument: { uri, version: 2 },
    contentChanges: [{ text: "type   M :int\nlet a: M = 1" }],
  });
  // Nothing uses `a` (U4).
  assert.deepEqual((await sent).params.diagnostics.map((d) => [d.code, ...where(d.range)]), [["U4", 1, 4, 5], ["U13", 1, 12, 12]]);
  const { result } = await lsp.request("textDocument/formatting", { textDocument: { uri }, options: {} });
  assert.equal(result[0].newText, "type M: int\n\nlet a: M = 1\n");
});

test("an unknown request is answered with an error", async () => {
  const answer = await lsp.request("textDocument/completion", at(0, 0));
  assert.equal(answer.error.code, -32601);
});

test("an operation goes to its op line, and is not renamed", async () => {
  const sent = lsp.nextNotification();
  const ops = { uri: "file:///ops.bm", languageId: "buttermilk", version: 1, text: "type M: int\nop M: +, -\nlet a: M = 1 + 2" };
  lsp.notify("textDocument/didOpen", { textDocument: ops });
  await sent;
  const position = { textDocument: { uri: ops.uri }, position: { line: 2, character: 13 } };
  const definition = await lsp.request("textDocument/definition", position);
  assert.deepEqual(where(definition.result.range), [1, 6, 7]);
  const rename = await lsp.request("textDocument/rename", { ...position, newName: "x" });
  assert.equal(rename.result, null);
});

test("in text, highlight and hover show the escape under the cursor", async () => {
  const sent = lsp.nextNotification();
  const doc = { uri: "file:///text.bm", languageId: "buttermilk", version: 1, text: 'type B: string\nlet a: B = "é\\n\\"x"' };
  lsp.notify("textDocument/didOpen", { textDocument: doc });
  await sent;
  const on = (character) => ({ textDocument: { uri: doc.uri }, position: { line: 1, character } });
  const second = await lsp.request("textDocument/documentHighlight", on(16));
  assert.deepEqual(second.result.map((h) => where(h.range)), [[1, 15, 17]]);
  const first = await lsp.request("textDocument/hover", on(13));
  assert.equal(first.result.contents.value, "`\\n`: a line break");
  const plain = await lsp.request("textDocument/documentHighlight", on(12));
  assert.deepEqual(plain.result, []);
});

test("a type's function: its name, where declared and called, and its parameters", async () => {
  const sent = lsp.nextNotification();
  const doc = {
    uri: "file:///money.bm",
    languageId: "buttermilk",
    version: 1,
    text: [
      "type Cents: int",
      "op Cents: +",
      "type Money: (amount: Cents)",
      "",
      "fn (money: Money) withTip(tip: Cents): Money {",
      "  return (amount = money.amount + tip)",
      "}",
      "",
      "let price: Money = (amount = 5)",
      "let total: Money = price.withTip(50)",
    ].join("\n"),
  };
  lsp.notify("textDocument/didOpen", { textDocument: doc });
  await sent;
  const on = (line, character) => ({ textDocument: { uri: doc.uri }, position: { line, character } });
  const highlight = await lsp.request("textDocument/documentHighlight", on(9, 26));
  assert.deepEqual(highlight.result.map((h) => where(h.range)), [[4, 18, 25], [9, 25, 32]]);
  const rename = await lsp.request("textDocument/rename", { ...on(4, 20), newName: "plus" });
  assert.deepEqual(rename.result.changes[doc.uri].map((e) => [...where(e.range), e.newText]), [
    [4, 18, 25, "plus"],
    [9, 25, 32, "plus"],
  ]);
  const hover = await lsp.request("textDocument/hover", on(9, 26));
  assert.equal(hover.result.contents.value, "```buttermilk\nfn (money: Money) withTip(tip: Cents): Money {\n```");
  const hints = await lsp.request("textDocument/inlayHint", {
    textDocument: { uri: doc.uri },
    range: { start: { line: 0, character: 0 }, end: { line: 10, character: 0 } },
  });
  assert.deepEqual(hints.result.map((h) => [h.position.line, h.position.character, h.label]), [[9, 33, "tip:"]]);
});

test("a function's contract: hover shows it, and renaming a parameter renames its clause", async () => {
  const sent = lsp.nextNotification();
  const doc = {
    uri: "file:///contract.bm",
    languageId: "buttermilk",
    version: 1,
    text: [
      "type Stock: int",
      "op Stock: -",
      "",
      "fn removeOne(stock: Stock): Stock",
      "  requires stock > 0",
      "  ensures result >= 0",
      "{",
      "  return stock - 1",
      "}",
      "",
      "let left: Stock = removeOne(5)",
    ].join("\n"),
  };
  lsp.notify("textDocument/didOpen", { textDocument: doc });
  await sent;
  const on = (line, character) => ({ textDocument: { uri: doc.uri }, position: { line, character } });
  const hover = await lsp.request("textDocument/hover", on(10, 20));
  assert.equal(
    hover.result.contents.value,
    "```buttermilk\nfn removeOne(stock: Stock): Stock\nrequires stock > 0\nensures result >= 0\n```",
  );
  const rename = await lsp.request("textDocument/rename", { ...on(3, 14), newName: "count" });
  assert.deepEqual(rename.result.changes[doc.uri].map((e) => where(e.range)), [[3, 13, 18], [4, 11, 16], [7, 9, 14]]);
  const result = await lsp.request("textDocument/hover", on(5, 11));
  assert.equal(result.result.contents.value, "```buttermilk\nresult: Stock\n```");
  const messy = { uri: "file:///messy.bm", languageId: "buttermilk", version: 1,
    text: "type Stock: int\nfn keep(stock: Stock): Stock requires stock>0 ensures result >=  -1 { return stock }" };
  const opened = lsp.nextNotification();
  lsp.notify("textDocument/didOpen", { textDocument: messy });
  await opened;
  const formatted = await lsp.request("textDocument/formatting", { textDocument: { uri: messy.uri }, options: {} });
  assert.equal(formatted.result[0].newText,
    "type Stock: int\n\nfn keep(stock: Stock): Stock\n  requires stock > 0\n  ensures result >= -1\n{\n  return stock\n}\n");
});

test("a saved file's name is checked too (N1), and an unsaved document's is not", async () => {
  const named = lsp.nextNotification();
  lsp.notify("textDocument/didOpen", {
    textDocument: { uri: "file:///work/myPoints.bm", languageId: "buttermilk", version: 1, text: "type m: int" },
  });
  const { params } = await named;
  // N1 at the start, covering nothing; the text's own error still shown.
  assert.deepEqual(params.diagnostics.map((d) => [d.code, ...where(d.range)]),
    [["N1", 0, 0, 0], ["T3", 0, 5, 6], ["U1", 0, 5, 6], ["U13", 0, 11, 11]]);
  assert.match(params.diagnostics[0].message, /my_points\.bm/);
  const unsaved = lsp.nextNotification();
  lsp.notify("textDocument/didOpen", {
    textDocument: { uri: "untitled:Untitled-1", languageId: "buttermilk", version: 1, text: "type M: int" },
  });
  assert.deepEqual((await unsaved).params.diagnostics.map((d) => d.code), ["U1", "U13"]);
});

test("a failed requirement highlights the actual argument, including a named zero", async () => {
  const sent = lsp.nextNotification();
  const source = [
    "type Stock: int",
    "op Stock: -",
    "fn removeOne(x: Stock): Stock requires x > 0 ensures result >= 0 { return x - 1 }",
    "let empty: Stock = 0",
    "entry fn run(): Stock { return removeOne(empty) }",
  ].join("\n");
  lsp.notify("textDocument/didOpen", {
    textDocument: { uri: "file:///stock.bm", languageId: "buttermilk", version: 1, text: source },
  });
  const { params } = await sent;
  assert.deepEqual(params.diagnostics.map((d) => [d.code, ...where(d.range)]), [["K4", 4, 41, 46]]);
  assert.match(params.diagnostics[0].message, /x > 0/);
  const [related] = params.diagnostics[0].relatedInformation;
  assert.equal(related.location.uri, "file:///stock.bm");
  assert.deepEqual(where(related.location.range), [2, 39, 44]);
  assert.equal(related.message, "`removeOne` requires `x > 0`");
});

test("a proved check is marked: after its guarantee, and at the end of a call's line", async () => {
  const sent = lsp.nextNotification();
  const doc = { uri: "file:///proved.bm", languageId: "buttermilk", version: 1, text: [
    "type Stock: int",
    "op Stock: -",
    "fn removeOne(x: Stock): Stock",
    "  requires x > 0",
    "  ensures result >= 0",
    "{",
    "  return x - 1",
    "}",
    "entry fn run(): Stock {",
    "  return removeOne(5)",
    "}",
  ].join("\n") };
  lsp.notify("textDocument/didOpen", { textDocument: doc });
  assert.deepEqual((await sent).params.diagnostics, []);
  const hints = await lsp.request("textDocument/inlayHint", {
    textDocument: { uri: doc.uri },
    range: { start: { line: 0, character: 0 }, end: { line: 11, character: 0 } },
  });
  assert.deepEqual(hints.result.map((h) => [h.position.line, h.position.character, h.label, h.tooltip]), [
    [9, 19, "x:", undefined],
    [9, 21, "✓ x > 0", "`removeOne` requires `x > 0`: the argument is 5"],
    [4, 21, "✓ proved", "`removeOne` guarantees `result >= 0`: its result is between 0 and 2147483646"],
  ]);
});

test("a guarantee compared with the input is marked after the input's name", async () => {
  const sent = lsp.nextNotification();
  const doc = { uri: "file:///relational.bm", languageId: "buttermilk", version: 1, text: [
    "type Stock: int",
    "op Stock: -",
    "fn removeOne(stock: Stock): Stock",
    "  requires stock - 1 >= 0",
    "  ensures result + 1 == stock",
    "{",
    "  return stock - 1",
    "}",
    "entry fn run(): Stock {",
    "  return removeOne(5)",
    "}",
  ].join("\n") };
  lsp.notify("textDocument/didOpen", { textDocument: doc });
  assert.deepEqual((await sent).params.diagnostics, []);
  const hints = await lsp.request("textDocument/inlayHint", {
    textDocument: { uri: doc.uri },
    range: { start: { line: 0, character: 0 }, end: { line: 11, character: 0 } },
  });
  assert.deepEqual(hints.result.map((h) => [h.position.line, h.position.character, h.label]), [
    [9, 19, "stock:"],
    [9, 21, "✓ stock - 1 >= 0"],
    [4, 29, "✓ proved"],
  ]);
});

test("a field the result copies from the input is marked after the input's field", async () => {
  const sent = lsp.nextNotification();
  const doc = { uri: "file:///field.bm", languageId: "buttermilk", version: 1, text: [
    "type Cents: int",
    "type Currency: string",
    "type Money: (amount: Cents, currency: Currency)",
    "fn (money: Money) kept(): Money",
    "  ensures result.currency == money.currency",
    "{",
    "  return (amount = money.amount, currency = money.currency)",
    "}",
    "entry fn run(): Money {",
    "  let price: Money = (amount = 5, currency = \"EUR\")",
    "  return price.kept()",
    "}",
  ].join("\n") };
  lsp.notify("textDocument/didOpen", { textDocument: doc });
  assert.deepEqual((await sent).params.diagnostics, []);
  const hints = await lsp.request("textDocument/inlayHint", {
    textDocument: { uri: doc.uri },
    range: { start: { line: 0, character: 0 }, end: { line: 12, character: 0 } },
  });
  const proved = hints.result.find((h) => h.label === "✓ proved");
  assert.deepEqual([proved.position.line, proved.position.character], [4, 43]);
  assert.match(proved.tooltip, /by copying the input field/);
  const facts = await lsp.request("buttermilk/facts", {
    textDocument: { uri: doc.uri }, position: { line: 4, character: 0 },
  }).then((r) => r.result);
  assert.deepEqual(facts.checks.map((c) => [c.proved, c.detail]),
    [[true, "the result field is copied from the input"]]);
});

test("a guarantee written as an expression is marked when the verifier proves it", async () => {
  const lines = [
    "type Minute: int in 0..<60",
    "op Minute: <=",
    "type PushesPerHour: four | six",
    "fn slotLength(pushesPerHour: PushesPerHour): Minute { return match pushesPerHour { four => 15 six => 10 } }",
    "fn slotStart(pushesPerHour: PushesPerHour, minute: Minute): Minute",
    "  ensures result == minute / slotLength(pushesPerHour) * slotLength(pushesPerHour)",
    "{ return match pushesPerHour {",
    "four => if 45 <= minute { 45 } else if 30 <= minute { 30 } else if 15 <= minute { 15 } else { 0 }",
    "six => if 50 <= minute { 50 } else if 40 <= minute { 40 } else if 30 <= minute { 30 } " +
      "else if 20 <= minute { 20 } else if 10 <= minute { 10 } else { 0 } } }",
    "entry fn run(pushesPerHour: PushesPerHour, minute: Minute): Minute { return slotStart(pushesPerHour, minute) }",
  ];
  const sent = lsp.nextNotification();
  const doc = { uri: "file:///slots.bm", languageId: "buttermilk", version: 1, text: lines.join("\n") };
  lsp.notify("textDocument/didOpen", { textDocument: doc });
  assert.deepEqual((await sent).params.diagnostics, []);
  const hints = await lsp.request("textDocument/inlayHint", {
    textDocument: { uri: doc.uri },
    range: { start: { line: 0, character: 0 }, end: { line: 10, character: 0 } },
  });
  const claim = hints.result.find((h) => h.position.line === 5);
  assert.deepEqual([claim.position.character, claim.label], [lines[5].length, "✓ proved"]);
  assert.match(claim.tooltip, /`slotStart` guarantees this for every input its requirements accept/);
});

test("a relational requirement: marked where it holds, linked to its clause where it does not", async () => {
  const program = (args) => [
    "type Money: int in 0..<10",
    "fn withdraw(balance: Money, amount: Money): Money",
    "  unwraps Money",
    "  requires amount <= balance",
    "{",
    "  return Money(balance - amount)",
    "}",
    `entry fn run(): Money { return withdraw(${args}) }`,
  ].join("\n");
  const open = async (uri, text) => {
    const sent = lsp.nextNotification();
    lsp.notify("textDocument/didOpen", { textDocument: { uri, languageId: "buttermilk", version: 1, text } });
    return (await sent).params.diagnostics;
  };
  assert.deepEqual(await open("file:///holds.bm", program("5, 3")), []);
  const hints = await lsp.request("textDocument/inlayHint", {
    textDocument: { uri: "file:///holds.bm" },
    range: { start: { line: 0, character: 0 }, end: { line: 9, character: 0 } },
  });
  const mark = hints.result.find((h) => h.label === "✓ amount <= balance");
  assert.equal(mark.position.line, 7);
  assert.match(mark.tooltip, /^`withdraw` requires `amount <= balance`: it holds/);
  const facts = await lsp.request("buttermilk/facts", {
    textDocument: { uri: "file:///holds.bm" }, position: { line: 7, character: 0 },
  });
  assert.deepEqual(facts.result.checks.map((c) => [c.check, c.proved]),
    [["`withdraw` requires `amount <= balance`", true]]);
  const [broken] = await open("file:///breaks.bm", program("3, 5"));
  assert.equal(broken.code, "K4");
  const [related] = broken.relatedInformation;
  assert.deepEqual(where(related.location.range), [3, 11, 28]);
  assert.equal(related.message, "`withdraw` requires `amount <= balance`");
});

test("a call requirement proved by an arithmetic helper guarantee has an inlay hint", async () => {
  const uri = "file:///shifted_call.bm";
  const lines = [
    "type Amount: long type Stock: (available: Amount) op Amount: <",
    "fn cap(quantity: Amount, stock: Stock): Amount",
    "  requires quantity < stock.available",
    "  ensures result <= stock.available - 1",
    "{ return if quantity < stock.available { quantity } else { quantity } }",
    "fn ship(quantity: Amount, stock: Stock): Amount",
    "  requires quantity < stock.available",
    "{ return if quantity < stock.available { quantity } else { stock.available } }",
    "fn schedule(quantity: Amount, stock: Stock): Amount",
    "  requires quantity < stock.available",
    "{ return ship(cap(quantity, stock), stock) }",
    "entry fn run(): Amount { return schedule(2, (available = 3)) }",
  ];
  const sent = lsp.nextNotification();
  lsp.notify("textDocument/didOpen", { textDocument: {
    uri, languageId: "buttermilk", version: 1, text: lines.join("\n"),
  } });
  assert.deepEqual((await sent).params.diagnostics, []);
  const hints = await lsp.request("textDocument/inlayHint", {
    textDocument: { uri },
    range: { start: { line: 0, character: 0 }, end: { line: lines.length, character: 0 } },
  });
  assert.ok(hints.result.some((hint) =>
    hint.position.line === 10 && hint.tooltip?.startsWith("`ship` requires `quantity < stock.available`: it holds")));
});

test("facts at the cursor: the ranges known after its line, and the checks on it", async () => {
  const facts = (line) => lsp.request("buttermilk/facts", {
    textDocument: { uri: "file:///proved.bm" }, position: { line, character: 0 },
  }).then((r) => r.result);
  assert.deepEqual(await facts(2), { line: 6, facts: [{ name: "x", range: "at least 1" }], checks: [] });
  assert.deepEqual((await facts(4)).checks, [{ check: "`removeOne` guarantees `result >= 0`",
    proved: true, detail: "its result is between 0 and 2147483646" }]);
  assert.deepEqual(await facts(9), { line: 9, facts: [], checks: [{ check: "`removeOne` requires `x > 0`",
    proved: true, detail: "the argument is 5" }] });
  assert.equal(await facts(0), null);
});

test("a requirement on a field plus an argument reports their sum", async () => {
  const uri = "file:///sum.bm";
  lsp.notify("textDocument/didOpen", { textDocument: { uri, languageId: "buttermilk", version: 1, text: [
    "type Cents: int",
    "op Cents: +",
    "type Money: (amount: Cents)",
    "let price: Money = (amount = 500)",
    "fn (money: Money) withTip(tip: Cents): Money",
    "  requires money.amount + tip <= 2147483647",
    "  requires money.amount + tip >= -2147483648",
    "  ensures result.amount == money.amount + tip",
    "{",
    "  return (amount = money.amount + tip)",
    "}",
    "entry fn run(): Money {",
    "  return price.withTip(50)",
    "}",
  ].join("\n") } });
  const result = await lsp.request("buttermilk/facts", {
    textDocument: { uri }, position: { line: 12, character: 0 },
  }).then((r) => r.result);
  assert.deepEqual(result.checks.map((c) => c.detail), ["the sum is 550", "the sum is 550"]);
});

test("a requirement on a field reports the field's value", async () => {
  const uri = "file:///fields.bm";
  lsp.notify("textDocument/didOpen", { textDocument: { uri, languageId: "buttermilk", version: 1, text: [
    "type Meters: int",
    "op Meters: +",
    "type Square: (side: Meters)",
    "fn grown(square: Square): Square",
    "  requires square.side >= 0",
    "  requires square.side <= 99",
    "  ensures result.side >= 1",
    "{",
    "  return (side = square.side + 1)",
    "}",
    "let small: Square = (side = 5)",
    "entry fn run(): Square {",
    "  return grown(small)",
    "}",
  ].join("\n") } });
  const result = await lsp.request("buttermilk/facts", {
    textDocument: { uri }, position: { line: 12, character: 0 },
  }).then((r) => r.result);
  assert.deepEqual(result.checks.map((c) => c.detail), ["`square.side` is 5", "`square.side` is 5"]);
  const guarantee = await lsp.request("buttermilk/facts", {
    textDocument: { uri }, position: { line: 6, character: 0 },
  }).then((r) => r.result);
  assert.match(guarantee.checks[0].detail, /^`result\.side` is /);
});

test("facts on a long: a long's limits are no bound", async () => {
  const uri = "file:///deadline.bm";
  lsp.notify("textDocument/didOpen", { textDocument: { uri, languageId: "buttermilk", version: 1, text: [
    "type Seconds: long",
    "op Seconds: +",
    "fn later(now: Seconds): Seconds",
    "  requires now <= 9223372036854775777",
    "{",
    "  return now + 30",
    "}",
    "entry fn run(): Seconds {",
    "  return later(100)",
    "}",
  ].join("\n") } });
  const result = await lsp.request("buttermilk/facts", {
    textDocument: { uri }, position: { line: 2, character: 0 },
  }).then((r) => r.result);
  assert.deepEqual(result.facts, [{ name: "now", range: "at most 9223372036854775777" }]);
});

test("a document's imports load from its folder, an open one as it stands", async () => {
  const dir = mkdtempSync(join(tmpdir(), "buttermilk lsp-"));
  writeFileSync(join(dir, "shapes.bm"), "type Side: int\ntype Square: (side: Side)\n");
  const app = {
    uri: pathToFileURL(join(dir, "app.bm")).href,
    languageId: "buttermilk",
    version: 1,
    text: "import shapes { Square }\n\nentry fn keep(s: Square): Square {\n  return s\n}\n",
  };
  const opened = lsp.nextNotification();
  lsp.notify("textDocument/didOpen", { textDocument: app });
  assert.deepEqual((await opened).params, { uri: app.uri, diagnostics: [] });
  // The imported file open with an error, not saved: the file importing it shows it, at
  // its import (I5).
  const broken = lsp.mark();
  lsp.notify("textDocument/didOpen", {
    textDocument: { uri: pathToFileURL(join(dir, "shapes.bm")).href, languageId: "buttermilk", version: 1, text: "type Square: (side: Nothing)\n" },
  });
  const rechecked = await lsp.diagnosticsAfter(broken, app.uri);
  assert.deepEqual(rechecked.map((d) => [d.code, ...where(d.range)]), [["I5", 0, 7, 13]]);
  // A file not there, I1.
  const missing = lsp.mark();
  lsp.notify("textDocument/didChange", {
    textDocument: { uri: app.uri, version: 2 },
    contentChanges: [{ text: app.text.replace("shapes", "circles") }],
  });
  assert.deepEqual((await lsp.diagnosticsAfter(missing, app.uri)).map((d) => d.code), ["I1"]);
});

