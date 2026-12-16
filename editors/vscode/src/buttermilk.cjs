// The `buttermilk` command, on a document's text: `check` for its errors, and
// `fmt` for its canonical layout. The language decides both; this only runs the
// command and reads what it prints. Kept apart from the editor so that tests can
// run it with Node alone.

const { execFile } = require("node:child_process");
const { mkdtempSync, readFileSync, rmSync, writeFileSync } = require("node:fs");
const { tmpdir } = require("node:os");
const { join } = require("node:path");

// One error as `Error.render` in lean/Buttermilk/Error.lean writes it.
const errorPattern =
  /^error\[(\w+)\]: (.*)\n {2}at (\d+):(\d+)\n {2}found: (.*)\n {2}write: (.*)$/gm;

/** The errors in what `buttermilk check` prints: each with its code, message,
 * line and column (from 1, as Lean counts them), how many characters it covers,
 * and what to write instead. */
function parseErrors(output) {
  return [...output.matchAll(errorPattern)].map(([, code, message, line, column, found, fix]) => {
    // `c` in `celsius` is one character; `Kelvin` is the word; end of file is none.
    const quoted = found.match(/^`([^`]*)`/);
    return {
      code,
      message,
      line: Number(line),
      column: Number(column),
      length: quoted ? [...quoted[1]].length : 0,
      fix,
    };
  });
}

/** Run a command on text, through a file, as the commands read files. */
function onText(executable, command, text) {
  const dir = mkdtempSync(join(tmpdir(), "buttermilk-"));
  const file = join(dir, "file.bm");
  writeFileSync(file, text);
  return new Promise((resolve, reject) => {
    execFile(executable, [command, file], (error, stdout, stderr) => {
      try {
        // Exit 1 is an answer: the file has errors. Anything else is a failure.
        if (error && error.code !== 1) reject(error);
        else resolve({ ok: !error, stdout, stderr, text: readFileSync(file, "utf8") });
      } finally {
        rmSync(dir, { recursive: true, force: true });
      }
    });
  });
}

/** The errors `buttermilk check` finds in the text. */
async function check(executable, text) {
  const { stderr } = await onText(executable, "check", text);
  return parseErrors(stderr);
}

/** The text in the canonical layout, or undefined if it cannot be read. */
async function format(executable, text) {
  const result = await onText(executable, "fmt", text);
  return result.ok ? result.text : undefined;
}

module.exports = { parseErrors, check, format };
