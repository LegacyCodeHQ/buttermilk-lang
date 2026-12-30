import assert from "node:assert/strict";
import { execFileSync } from "node:child_process";
import { mkdtempSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { generate } from "./generate.mjs";

const [buttermilk, reference] = process.argv.slice(2);
const readIR = path => JSON.parse(execFileSync(buttermilk, ["ir", path], { encoding: "utf8" }));
const ir = readIR("targets/blood/example.bm");

// A public entry can pass a local integer to a private helper.
const output = generate(ir);
assert.equal(output, `@derive(Copy)
pub struct BmCount {
    pub value: i32,
}

priv fn bm_identity(bm_n: BmCount) -> BmCount {
    bm_n
}

pub fn bm_run() -> BmCount {
    let bm_answer: BmCount = BmCount { value: 42 }
    bm_identity(bm_answer)
}
`);

// Reject unknown versions, representations and effects before emitting a library.
assert.throws(() => generate({ ...ir, version: "future" }), /version/);
assert.throws(() => generate({ ...ir, types: [{ name: "Fraction", stored: "double" }] }), /type Fraction/);
const unknownNeed = structuredClone(ir);
unknownNeed.functions[1].needs.push("Console");
assert.throws(() => generate(unknownNeed), /unknown platform contract Console/);

const stockPath = "targets/conformance/examples/stock.bm";
const stock = generate(readIR(stockPath));
assert.match(stock, /@overflow\(wrap\)/);
assert.match(stock, /bmop_subtract_BmStock\(bm_stock, BmStock \{ value: 1 \}\)/);

const defaultsPath = "targets/blood/defaults.bm";
const defaults = generate(readIR(defaultsPath));
assert.match(defaults, /pub struct BmCounters/);
assert.match(defaults, /bm_total: bmvalue_defaultCount\(\)/);
assert.match(defaults, /bmvalue_defaults\(\)\)\.bm_reserved/);

const choicesPath = "targets/blood/choices.bm";
const choicesIR = readIR(choicesPath);
const choices = generate(choicesIR);
assert.match(choices, /pub enum BmPreview/);
assert.match(choices, /Reading\(BmIndex, BmRequest\)/);
assert.match(choices, /BmPreview\.Reading\(bm_file, bm_request\)/);
// Constructor field order in the IR must not affect positional payloads.
choicesIR.functions.find(f => f.name === "start").returnValue.parts.reverse();
assert.equal(generate(choicesIR), choices);

const platformPath = "targets/blood/platform.bm";
const platformIR = readIR(platformPath);
const platform = generate(platformIR);
assert.match(platform, /pub service BmSensor \{/);
assert.match(platform, /fn bm_record\(bm_channel: BmReading\) -> \(\)/);
assert.match(platform, /needs \{ BmSensor, BmCalibration \}/);
assert.match(platform, /BmSensor\.bm_record\(bm_channel\)\n    let bm_actual: BmReading = BmSensor\.bm_read\(bm_channel\)/);
assert.match(platform, /BmCalibration\.bm_read\(bm_channel\)/);
for (const condition of ["promises", "assumes"]) {
  const annotated = structuredClone(platformIR);
  annotated.contracts[0].operations[0][condition].push("a host obligation");
  assert.throws(() => generate(annotated), /promises or assumptions in Sensor.read/);
}

const stringsPath = "targets/blood/strings.bm";
const strings = generate(readIR(stringsPath));
assert.match(strings, /pub struct BmPath \{\n    pub value: str,/);
assert.doesNotMatch(strings, /@derive\(Copy\)\s+pub (?:struct|enum) Bm(?:Path|Pair|PathPreview)\b/);
assert.match(strings, /BmPair \{ bm_first: bm_path\.clone\(\), bm_second: bm_path\.clone\(\) \}/);
assert.match(strings, /café\/\$\$name/);

const listsPath = "targets/blood/lists.bm";
const lists = generate(readIR(listsPath));
assert.match(lists, /pub value: Vec<BmLabel>/);
assert.match(lists, /for bm_label in move collection_bm_/);

const numbersPath = "targets/blood/numbers.bm";
const numbers = generate(readIR(numbersPath));
assert.match(numbers, /pub value: i64/);
assert.match(numbers, /pub type BmPosition_Value = i64 where self >= 0 && self < 9223372036854775807/);

const matchingPath = "targets/blood/matching.bm";
const matching = generate(readIR(matchingPath));
assert.match(matching, /match bm_choice/);
assert.match(matching, /bm_tag_BmFolderChoice/);

// Compile and execute the generated programs against the Lean reference.
let version;
try {
  version = execFileSync("blood", ["--version"], { encoding: "utf8" }).trim();
} catch (error) {
  if (error.code !== "ENOENT") throw error;
  console.error("Blood 0.0.19 is required on PATH. See targets/blood/README.md.");
  process.exit(1);
}
assert.match(version, /^blood 0\.0\.19(?: |$)/, `Expected Blood 0.0.19, found ${version}`);
const transcript = execFileSync(reference, [stockPath], { encoding: "utf8" });
const sale = /^test sale\n  run\(\)\n  returns (-?\d+)\n?$/.exec(transcript);
assert.ok(sale, `Unexpected Lean reference output: ${transcript}`);
const expected = Number(sale[1]);
const defaultsTranscript = execFileSync(reference, [defaultsPath], { encoding: "utf8" });
const availability = /^test defaultAvailability\n  available\(\)\n  returns (-?\d+)\n?$/.exec(defaultsTranscript);
assert.ok(availability, `Unexpected Lean reference output: ${defaultsTranscript}`);
const expectedAvailability = Number(availability[1]);
const choicesTranscript = execFileSync(reference, [choicesPath], { encoding: "utf8" });
assert.match(choicesTranscript, /^test emptyPreview\n  initial\(\)\n  returns empty$/m);
const reading = /^test readingPreview\n  start\(3, 17\)\n  returns reading\(file = (\d+), request = (\d+)\)$/m.exec(choicesTranscript);
const showing = /^test showingPreview\n  finish\(3\)\n  returns showing\(file = (\d+)\)$/m.exec(choicesTranscript);
assert.ok(reading && showing, `Unexpected Lean reference output: ${choicesTranscript}`);
const platformTranscript = execFileSync(reference, [platformPath], { encoding: "utf8" });
const adjusted = /^test adjustedReading\n  adjusted\(3\)\n  Sensor\.record\(3\)\n  Sensor\.read\(3\)\n  Calibration\.read\(3\)\n  returns (-?\d+)\n?$/.exec(platformTranscript);
assert.ok(adjusted, `Unexpected Lean reference output: ${platformTranscript}`);

const stringsTranscript = execFileSync(reference, [stringsPath], { encoding: "utf8" });
const spelling = /^test literalPath\n  spelling\(\)\n  returns (".*")$/m.exec(stringsTranscript);
const preview = /^test previewPath\n  preview\("draft"\)\n  Reader\.read\("draft"\)\n  returns opened\(pair = \(first = (".*?"), second = (".*?")\)\)$/m.exec(stringsTranscript);
assert.ok(spelling && preview, `Unexpected Lean reference output: ${stringsTranscript}`);
assert.match(stringsTranscript, /^test equalPath\n  compare\("same", "same"\)\n  returns same$/m);
assert.match(stringsTranscript, /^test differentPaths\n  compare\("a", "b"\)\n  returns different$/m);

// Compare against the reference using Blood raw strings, independently of the
// generator's quoting and interpolation escaping.
function rawString(quoted) {
  const text = JSON.parse(quoted);
  let delimiter = "#";
  while (text.includes('"' + delimiter)) delimiter += "#";
  return `r${delimiter}"${text}"${delimiter}`;
}

const listTranscript = execFileSync(reference, [listsPath], { encoding: "utf8" });
assert.match(listTranscript, /^test emptyList\n  emptyLabels\(\)\n  returns \[\]$/m);
assert.match(listTranscript, /^test literalOrder\n  literals\(\)\n  returns \["first", "second"\]$/m);
assert.match(listTranscript, /^test foldKeepsOriginal\n  collect\(\["one", "two"\], "three"\)\n  returns \(original = \["one", "two"\], extended = \["one", "two", "three"\]\)$/m);

const numericTranscript = execFileSync(reference, [numbersPath], { encoding: "utf8" });
assert.match(numericTranscript, /^test wrapsWide\n  advance\(9223372036854775807\)\n  returns -9223372036854775808$/m);
assert.match(numericTranscript, /^test comparesWide\n  relation\(9007199254740992\)\n  returns below$/m);
assert.match(numericTranscript, /^test comparesThreshold\n  relation\(9007199254740993\)\n  returns high$/m);
assert.match(numericTranscript, /^test precisePosition\n  readPosition\(\)\n  PositionReader\.read\(\)\n  returns 9007199254740993$/m);

const matchTranscript = execFileSync(reference, [matchingPath], { encoding: "utf8" });
assert.match(matchTranscript, /^test matchedPayload\n  report\(compared\(prior = "draft", current = "published"\)\)\n  returns \(choice = compared\(prior = "draft", current = "published"\), label = "published"\)$/m);
assert.match(matchTranscript, /^test activeChoice\n  active\(selected\(label = "notes"\)\)\n  returns "yes"$/m);
assert.match(matchTranscript, /^test inactiveChoice\n  active\(dismissed\)\n  returns "no"$/m);

const root = mkdtempSync(join(tmpdir(), "buttermilk-"));
const cwd = join(root, "sample");
try {
  execFileSync("blood", ["new", cwd], { stdio: "inherit" });
  writeFileSync(join(cwd, "main.blood"), `namespace sample

${stock}
${defaults}
${choices}
${platform}
${strings}
${lists}
${numbers}
${matching}
layer PositionFixture: BmPositionReader {
  fn bm_read() -> BmPosition { BmPosition { value: BmPosition_Value(9007199254740993) } }
}

layer ReaderFixture: BmReader {
  fn bm_read(path: BmPath) -> BmPath {
    if path.value == ${rawString(preview[1])} {
      BmPath { value: ${rawString(preview[2])} }
    } else {
      BmPath { value: "unexpected path" }
    }
  }
}

layer SensorFixture: BmSensor {
  fn bm_record(_channel: BmReading) -> () { () }
  fn bm_read(channel: BmReading) -> BmReading { BmReading { value: channel.value + 14 } }
}

layer CalibrationFixture: BmCalibration {
  fn bm_read(channel: BmReading) -> BmReading { BmReading { value: channel.value + 2 } }
}

pub fn main() -> u8 {
  let platform_ok = provide { SensorFixture, CalibrationFixture } {
    bm_adjusted(BmReading { value: 3 }).value == ${adjusted[1]}
  }
  let strings_ok = provide { ReaderFixture } { string_platform_matches_reference() }
  let position_ok = provide { PositionFixture } { bm_readPosition().value == 9007199254740993 }
  if bm_run().value == ${expected} && bm_available().value == ${expectedAvailability} && choices_match_reference() && platform_ok && strings_ok && string_values_match_reference() && lists_match_reference() && numbers_match_reference() && position_ok && matching_matches_reference() { 0 } else { 1 }
}

test "platform calls agree with Lean" {
  provide { SensorFixture, CalibrationFixture } {
    assert bm_adjusted(BmReading { value: 3 }).value == ${adjusted[1]}
  }
}

priv fn string_values_match_reference() -> bool {
  let spelling = bm_spelling()
  let pair = bm_repeated(spelling)
  let equal = bm_compare(spelling, spelling) is .Same
  let different = bm_compare(spelling, BmPath { value: "other" }) is .Different
  spelling.value == ${rawString(spelling[1])} && bm_firstPath(pair).value == spelling.value && pair.bm_second.value == spelling.value && equal && different
}

priv fn string_platform_matches_reference() -> bool needs { BmReader } {
  let result = bm_preview(BmPath { value: ${rawString(preview[1])} })
  match result {
    .Opened(pair) => pair.bm_first.value == ${rawString(preview[1])} && pair.bm_second.value == ${rawString(preview[2])},
    .Empty => false,
  }
}

test "string literals, copies and comparisons agree with Lean" {
  assert string_values_match_reference()
}

test "string platform operations agree with Lean" {
  provide { ReaderFixture } {
    assert string_platform_matches_reference()
  }
}

priv fn lists_match_reference() -> bool {
  let empty = bm_emptyLabels()
  let literals = bm_literals()
  let result = bm_collect(literals, BmLabel { value: "third" })
  empty.value.len() == 0 && literals.value.len() == 2 &&
    result.bm_original.value.len() == 2 && result.bm_original.value[0].value == "first" &&
    result.bm_extended.value.len() == 3 && result.bm_extended.value[0].value == "first" &&
    result.bm_extended.value[1].value == "second" && result.bm_extended.value[2].value == "third"
}

test "list literals, append, and fold agree with Lean" {
  assert lists_match_reference()
}

priv fn numbers_match_reference() -> bool {
  let wrapped = bm_advance(BmWide { value: 9223372036854775807 })
  let below = bm_relation(BmWide { value: 9007199254740992 }) is .Below
  let high = bm_relation(BmWide { value: 9007199254740993 }) is .High
  wrapped.value == (-9223372036854775807 - 1) && below && high
}

test "wide integers agree with Lean" {
  assert numbers_match_reference()
}

test "bounded platform values keep their exact width and reject invalid inputs" {
  provide { PositionFixture } {
    assert bm_readPosition().value == 9007199254740993
  }
  assert BmPosition_Value.check(-1) is .None
  assert BmPosition_Value.check(9223372036854775807) is .None
}

priv fn matching_matches_reference() -> bool {
  let draft = BmFolderLabel { value: "draft" }
  let published = BmFolderLabel { value: "published" }
  let choice = BmFolderChoice.Compared(draft, published)
  let report = bm_report(choice)
  let preserved = match report.bm_choice {
    .Compared(prior, current) => prior.value == "draft" && current.value == "published",
    _ => false,
  }
  preserved && report.bm_label.value == "published" && bm_active(choice).value == "yes" &&
    bm_active(BmFolderChoice.Dismissed).value == "no"
}

test "matches and choice comparisons agree with Lean" {
  assert matching_matches_reference()
}

test "stock sale agrees with Lean" {
  assert bm_run().value == ${expected}
}

test "immutable record defaults agree with Lean" {
  assert bm_available().value == ${expectedAvailability}
}

priv fn choices_match_reference() -> bool {
  let empty = match bm_initial() {
    .Empty => true,
    _ => false,
  }
  let reading = match bm_start(BmIndex { value: 3 }, BmRequest { value: 17 }) {
    .Reading(file, request) => file.value == ${reading[1]} && request.value == ${reading[2]},
    _ => false,
  }
  let showing = match bm_finish(BmIndex { value: 3 }) {
    .Showing(file) => file.value == ${showing[1]},
    _ => false,
  }
  empty && reading && showing
}

test "choice construction agrees with Lean" {
  assert choices_match_reference()
}

test "stock subtraction wraps at the i32 boundary" {
  let result = bmop_subtract_BmStock(BmStock { value: -2147483648 }, BmStock { value: 1 })
  assert result.value == 2147483647
}
`);
  for (const command of ["test", "check", "lint", "run"]) {
    execFileSync("blood", [command], { cwd, stdio: "inherit" });
  }
} finally {
  rmSync(root, { recursive: true, force: true });
}
