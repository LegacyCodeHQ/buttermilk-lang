// An error's related place in the same document is marked too, as Zed marks it.

import assert from "node:assert/strict";
import { createRequire } from "node:module";
import { test } from "node:test";

const { diagnosticsFor } = createRequire(import.meta.url)("../src/diagnostics.cjs");

const at = (line, start, end) => ({ start: { line, character: start }, end: { line, character: end } });

test("a broken clause is marked where it is written, linked back to the call", () => {
  const [error, note] = diagnosticsFor({
    uri: "file:///stock.bm",
    diagnostics: [{
      range: at(19, 14, 23), message: "cannot establish `stock > 0` for `sell`\nwrite: …", code: "K4", source: "buttermilk",
      relatedInformation: [{ location: { uri: "file:///stock.bm", range: at(11, 11, 20) }, message: "`sell` requires `stock > 0`" }],
    }],
  });
  assert.equal(error.severity, "error");
  assert.deepEqual(error.related, [{ uri: "file:///stock.bm", range: at(11, 11, 20), message: "`sell` requires `stock > 0`" }]);
  assert.equal(note.severity, "information");
  assert.deepEqual(note.range, at(11, 11, 20));
  assert.equal(note.message, "`sell` requires `stock > 0`: a call cannot meet it (K4)");
  assert.deepEqual(note.related, [{ uri: "file:///stock.bm", range: at(19, 14, 23), message: "cannot establish `stock > 0` for `sell`" }]);
});

test("a related place in another document, and an error with none, add no note", () => {
  const out = diagnosticsFor({
    uri: "file:///a.bm",
    diagnostics: [
      { range: at(0, 0, 1), message: "x", code: "K4", source: "buttermilk",
        relatedInformation: [{ location: { uri: "file:///b.bm", range: at(1, 0, 1) }, message: "y" }] },
      { range: at(2, 0, 1), message: "z", code: "U1", source: "buttermilk" },
    ],
  });
  assert.deepEqual(out.map((d) => d.severity), ["error", "error"]);
});
