import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generated] = process.argv.slice(2);
if (!reporterRoot || !generated) {
  console.error("usage: node compare-reporter-activity-assembly.mjs <reporter-app-root> <generated-repository_activity.ts>");
  process.exit(2);
}

const root = pathToFileURL(resolve(reporterRoot) + sep);
const { readPublishedActivity } = await import(new URL("src/adapters/d1/activity.ts", root));
const { parseActivityMonth } = await import(new URL("src/domain/calendar-activity.ts", root));
const { parseUtcDate, unixSeconds } = await import(new URL("src/domain/time.ts", root));
const { repositoryActivityDays, repositoryActivityWithCounts } = await import(pathToFileURL(resolve(generated)));

const seconds = iso => unixSeconds(Date.parse(iso) / 1000);
const projectTime = value => ({ value: BigInt(value) });
const projectPeriod = period => period.kind === "rolling"
  ? { $tag: "rolling" }
  : { $tag: "month", window: { startDay: BigInt(period.window.startDay), endDay: BigInt(period.window.endDay) } };
const projectHistory = historyStartsOn => historyStartsOn === null
  ? { $tag: "fullHistory" }
  : { $tag: "startsOn", day: BigInt(parseUtcDate(historyStartsOn)) };

const projectDayCount = ({ day, count }) => day === null
  ? { $tag: "noDay" }
  : { $tag: "countedDay", day: BigInt(day), count: BigInt(count) };

function projectActivity(activity) {
  if (activity.status === "unavailable") return { $tag: "unavailable", dailyCounts: [] };
  return {
    $tag: "available",
    verifiedThrough: BigInt(activity.verifiedThrough),
    dailyCounts: activity.dailyCounts.map(({ day, count }) => ({ day: { value: BigInt(day) }, count: BigInt(count) })),
  };
}

// The adapter still runs its real result assembly. The fixture provides the
// ordered, grouped rows returned by its SQL query.
function fixtureBinding(rows) {
  return {
    prepare() {
      return { bind: () => ({ all: async () => ({ results: rows }) }) };
    },
  };
}

const february = parseActivityMonth("2028-02");
const march = parseActivityMonth("2028-03");
assert.ok(february && march);
const periods = [{ kind: "rolling" }, february, march];
const times = ["2028-02-12T10:00:00Z", "2028-02-29T00:00:00Z", "2028-03-02T01:00:00Z"].map(seconds);
const verifications = ["2028-01-30T12:00:00Z", "2028-02-12T09:00:00Z", "2028-03-02T02:00:00Z"].map(seconds);
const histories = [null, "2028-01-30", "2028-02-10", "2028-03-03"];
const repository = { repositoryId: "42", repository: "example/activity", monitoring: "monitored" };

let checked = 0;
for (const period of periods) {
  for (const now of times) {
    for (const verifiedThrough of verifications) {
      for (const historyStartsOn of histories) {
        const row = { ...repository, verifiedThrough, historyStartsOn, day: null, count: 0 };
        const [expected] = await readPublishedActivity(fixtureBinding([row]), now, period);
        const actual = repositoryActivityDays(
          projectTime(now), projectPeriod(period), projectHistory(historyStartsOn), BigInt(verifiedThrough),
        );
        assert.deepEqual(actual, projectActivity(expected.activity), `repository coverage case ${checked + 1}`);
        checked++;
      }
    }
  }
}
console.log(`Reporter and Buttermilk agree on ${checked} repository coverage cases.`);

const sparseDays = [
  { day: null, count: 0 },
  { day: parseUtcDate("2028-01-30"), count: 9 },
  { day: parseUtcDate("2028-02-11"), count: 3 },
  { day: parseUtcDate("2028-02-13"), count: 4 },
];
let filled = 0;
for (const period of periods) {
  for (const now of times) {
    for (const verifiedThrough of verifications) {
      for (const historyStartsOn of histories) {
        const rows = sparseDays.map(day => ({ ...repository, verifiedThrough, historyStartsOn, ...day }));
        const [expected] = await readPublishedActivity(fixtureBinding(rows), now, period);
        const actual = repositoryActivityWithCounts(
          projectTime(now), projectPeriod(period), projectHistory(historyStartsOn),
          BigInt(verifiedThrough), sparseDays.map(projectDayCount),
        );
        assert.deepEqual(actual, projectActivity(expected.activity), `daily counts case ${filled + 1}`);
        filled++;
      }
    }
  }
}
console.log(`Reporter and Buttermilk agree on ${filled} daily counts cases.`);
