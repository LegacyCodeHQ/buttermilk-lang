import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generated] = process.argv.slice(2);
if (!reporterRoot || !generated) {
  console.error("usage: node compare-reporter-activity-days.mjs <reporter-app-root> <generated-activity_days.ts>");
  process.exit(2);
}

const root = pathToFileURL(resolve(reporterRoot) + sep);
const { activityDays: reporterActivityDays } = await import(new URL("src/domain/backfill.ts", root));
const { unixSeconds } = await import(new URL("src/domain/time.ts", root));
const { activityDays } = await import(pathToFileURL(resolve(generated)));

const secondsPerDay = 86_400;
const largestTimestamp = Number.MAX_SAFE_INTEGER;
const midnightSamples = [
  ...Array.from({ length: 33 }, (_, day) => day * secondsPerDay),
  ...["2026-01-01", "2026-04-01", "2028-02-29", "2028-03-01"].map(date => Date.parse(date) / 1000),
  Math.floor(largestTimestamp / secondsPerDay) * secondsPerDay,
];
const timestamps = new Set([largestTimestamp]);
for (const midnight of midnightSamples) {
  for (const offset of [-1, 0, 1, secondsPerDay - 1]) {
    const timestamp = midnight + offset;
    if (timestamp >= 0 && Number.isSafeInteger(timestamp)) timestamps.add(timestamp);
  }
}

for (const timestamp of timestamps) {
  const expected = reporterActivityDays(unixSeconds(timestamp)).map(({ day, count }) => ({
    day: { value: BigInt(day) },
    count: BigInt(count),
  }));
  assert.deepEqual(activityDays({ value: BigInt(timestamp) }), expected, `timestamp ${timestamp}`);
}

console.log(`Reporter and Buttermilk agree on all 30 activity rows for ${timestamps.size} timestamps.`);
