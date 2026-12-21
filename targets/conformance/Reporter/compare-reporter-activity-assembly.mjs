import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generated] = process.argv.slice(2);
if (!reporterRoot || !generated) {
  console.error("usage: node compare-reporter-activity-assembly.mjs <reporter-app-root> <generated-repository_activity.ts>");
  process.exit(2);
}

const root = pathToFileURL(resolve(reporterRoot) + sep);
const { createReporterHttp } = await import(new URL("src/adapters/http/activity.ts", root));
const { readPublishedActivity } = await import(new URL("src/adapters/d1/activity.ts", root));
const { parseActivityMonth } = await import(new URL("src/domain/calendar-activity.ts", root));
const { formatUtcDate, parseUtcDate, unixSeconds } = await import(new URL("src/domain/time.ts", root));
const { repositoryActivityDays, repositoryActivityWithCounts, repositoryActivities, activityResponse } = await import(pathToFileURL(resolve(generated)));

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
let omitted = 0;
for (const period of periods) {
  for (const now of times) {
    for (const verifiedThrough of verifications) {
      for (const historyStartsOn of histories) {
        const row = { ...repository, verifiedThrough, historyStartsOn, day: null, count: 0 };
        const [expected] = await readPublishedActivity(fixtureBinding([row]), now, period);
        if (!expected) {
          assert.deepEqual(repositoryActivities(projectTime(now), projectPeriod(period), [projectRow(row)]), [],
            `omitted repository coverage case ${checked + 1}`);
          checked++;
          omitted++;
          continue;
        }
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
        if (!expected) {
          assert.deepEqual(repositoryActivities(projectTime(now), projectPeriod(period), rows.map(projectRow)), [],
            `omitted daily counts case ${filled + 1}`);
          filled++;
          omitted++;
          continue;
        }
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
console.log(`Reporter and Buttermilk leave out the same ${omitted} quiet months.`);

function projectRow(row) {
  return {
    repositoryId: row.repositoryId,
    repository: row.repository,
    monitoring: { $tag: row.monitoring },
    publication: row.verifiedThrough === null
      ? { $tag: "noPublishedHistory" }
      : { $tag: "publishedThrough", verifiedThrough: BigInt(row.verifiedThrough), history: projectHistory(row.historyStartsOn) },
    dailyCount: projectDayCount(row),
  };
}

function projectRepository({ repositoryId, repository, monitoring, activity }) {
  return { repositoryId, repository, monitoring: { $tag: monitoring }, activity: projectActivity(activity) };
}

const grouped = [
  { ...repository, verifiedThrough: times[1], historyStartsOn: "2028-02-10", day: parseUtcDate("2028-02-11"), count: 3 },
  { ...repository, verifiedThrough: times[1], historyStartsOn: "2028-02-10", day: parseUtcDate("2028-02-13"), count: 9 },
  { repositoryId: "91", repository: "example/unavailable", monitoring: "unmonitored",
    verifiedThrough: null, historyStartsOn: null, day: null, count: 0 },
  { repositoryId: "9007199254740993", repository: "example/large-id", monitoring: "monitored",
    verifiedThrough: times[2], historyStartsOn: null, day: null, count: 0 },
];
const groupedExamples = [[], grouped.slice(0, 2), grouped.slice(2, 3), grouped, grouped.slice(2)];
let assembled = 0;
for (const period of periods) {
  for (const now of times) {
    for (const rows of groupedExamples) {
      const expected = (await readPublishedActivity(fixtureBinding(rows), now, period)).map(projectRepository);
      const actual = repositoryActivities(projectTime(now), projectPeriod(period), rows.map(projectRow));
      assert.deepEqual(actual, expected, `repository assembly case ${assembled + 1}`);
      assembled++;
    }
  }
}
console.log(`Reporter and Buttermilk agree on ${assembled} repository assembly cases.`);

function toHttpResponse({ window, repositories }) {
  return {
    window: {
      startDate: formatUtcDate(Number(window.startDay)),
      endDate: formatUtcDate(Number(window.endDay)),
    },
    repositories: repositories.map(({ repositoryId, repository, monitoring, activity }) => {
      const common = { repositoryId, repository, monitoringStatus: monitoring.$tag };
      if (activity.$tag === "unavailable") {
        return { ...common, activity: { status: "unavailable", dailyCounts: [] } };
      }
      return {
        ...common,
        activity: {
          status: "available",
          verifiedThrough: new Date(Number(activity.verifiedThrough) * 1000).toISOString().replace(".000Z", "Z"),
          dailyCounts: activity.dailyCounts.map(({ day, count }) => ({ date: formatUtcDate(Number(day.value)), count: Number(count) })),
        },
      };
    }),
  };
}

let responses = 0;
const token = "reporter-test-token";
for (const [period, query] of [[periods[0], ""], [february, "?month=2028-02"], [march, "?month=2028-03"]]) {
  for (const now of times) {
    for (const rows of groupedExamples) {
      const app = createReporterHttp({
        token,
        now: () => now,
        readRepositories: (asOf, selectedPeriod) => readPublishedActivity(fixtureBinding(rows), asOf, selectedPeriod),
      });
      const expected = await app.request(`/v1/activity${query}`, {
        headers: { Authorization: `Bearer ${token}` },
      });
      assert.equal(expected.status, 200);
      const actual = activityResponse(projectTime(now), projectPeriod(period), rows.map(projectRow));
      assert.deepEqual(toHttpResponse(actual), await expected.json(), `HTTP response case ${responses + 1}`);
      responses++;
    }
  }
}
console.log(`Reporter and Buttermilk agree on ${responses} activity responses.`);
