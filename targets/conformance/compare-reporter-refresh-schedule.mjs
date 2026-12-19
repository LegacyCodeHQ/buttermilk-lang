import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generatedPath] = process.argv.slice(2);
if (!reporterRoot || !generatedPath) {
  console.error("usage: node compare-reporter-refresh-schedule.mjs <reporter-app-root> <generated-refresh_schedule.ts>");
  process.exit(2);
}

const root = pathToFileURL(resolve(reporterRoot) + sep);
const { dailyCheckDue, recordDiscovery, utcDay } = await import(new URL("src/domain/refresh/schedule.ts", root));
const { unixSeconds, utcDayNumber } = await import(new URL("src/domain/time.ts", root));
const generated = await import(pathToFileURL(resolve(generatedPath)));

const timeValue = value => ({ value: BigInt(value) });
const lastCheck = day => day === undefined
  ? { $tag: "noCheck" }
  : { $tag: "checkedOn", day: timeValue(day) };

const dayStarts = [0, 86_400, 2_208_988_800];
const discoveryOutcomes = ["complete", "incomplete", "failed"];
const timestamps = [
  ...dayStarts.flatMap(start => [0, 599, 600, 601, 86_399].map(offset => start + offset)),
  Number.MAX_SAFE_INTEGER,
];
let cases = 0;

for (const timestamp of timestamps) {
  const now = unixSeconds(timestamp);
  const today = utcDay(now);
  for (const previous of [undefined, utcDayNumber(today - 1), today, utcDayNumber(today + 1)]) {
    const context = `timestamp ${now}, previous ${previous}`;
    const expected = dailyCheckDue(previous, now)
      ? { $tag: "dueToday", day: timeValue(today) }
      : { $tag: "skipCheck" };
    assert.deepEqual(generated.dailyCheckDue(lastCheck(previous), timeValue(now)), expected, context);
    cases++;

    for (const outcome of discoveryOutcomes) {
      const recorded = generated.recordDiscovery(lastCheck(previous), timeValue(now), { $tag: outcome });
      assert.deepEqual(recorded, lastCheck(recordDiscovery(previous, now, outcome)), `${context}, ${outcome}`);
      cases++;
    }
  }
}

console.log(`Reporter and Buttermilk agree on ${cases} daily scheduling and discovery cases.`);
