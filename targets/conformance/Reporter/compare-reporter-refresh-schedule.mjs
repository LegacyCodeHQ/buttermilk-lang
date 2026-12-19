import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generatedPath] = process.argv.slice(2);
if (!reporterRoot || !generatedPath) {
  console.error("usage: node compare-reporter-refresh-schedule.mjs <reporter-app-root> <generated-refresh_schedule.ts>");
  process.exit(2);
}

const root = pathToFileURL(resolve(reporterRoot) + sep);
const { completeThrough, dailyCheckDue, receivePush, recordDiscovery, recordTipCheck, utcDay } = await import(new URL("src/domain/refresh/schedule.ts", root));
const { refreshRequest, unixSeconds, utcDayNumber } = await import(new URL("src/domain/time.ts", root));
const { branchRef, commitSha } = await import(new URL("src/domain/git.ts", root));
const { repositoryId } = await import(new URL("src/domain/ids.ts", root));
const { createRefreshRequests } = await import(new URL("src/domain/refresh/state.ts", root));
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

const repository = repositoryId("9007199254740993");
const otherRepository = repositoryId("9007199254740992");
const main = branchRef("refs/heads/main");
const next = branchRef("refs/heads/next");
const currentTip = commitSha("a".repeat(40));
const newTip = commitSha("b".repeat(40));

function projectRefresh(state) {
  return {
    repositoryId: state.repositoryId,
    branch: state.trackedRef === undefined
      ? { $tag: "noTrackedBranch" }
      : { $tag: "tracked", ref: state.trackedRef },
    requested: BigInt(state.requested),
    completed: BigInt(state.completed),
    checked: lastCheck(state.lastCheckedUtcDay),
    verification: state.lastVerifiedTip === undefined
      ? { $tag: "noVerification" }
      : { $tag: "verified", sha: state.lastVerifiedTip.tip.value, checkedAt: timeValue(state.lastVerifiedTip.checkedAt) },
  };
}

function reporterUpdate(run) {
  try {
    return { $tag: "stateUpdated", state: projectRefresh(run()) };
  } catch (error) {
    assert.ok(error instanceof RangeError);
    assert.equal(error.message, "Invalid Reporter refreshRequest");
    return { $tag: "requestOutsideRange" };
  }
}

let pushes = 0;
let observations = 0;
const lastVerification = { tip: currentTip, checkedAt: unixSeconds(600) };
const observationCases = [{ kind: "failed" }, { kind: "observed", tip: currentTip }, { kind: "observed", tip: newTip }];

for (const trackedRef of [undefined, main]) {
  for (const requested of [4, Number.MAX_SAFE_INTEGER - 1, Number.MAX_SAFE_INTEGER]) {
    for (const lastCheckedUtcDay of [undefined, utcDayNumber(0), utcDayNumber(1)]) {
      const state = createRefreshRequests({
        repositoryId: repository,
        trackedRef,
        requested: refreshRequest(requested),
        completed: refreshRequest(3),
        lastCheckedUtcDay,
        lastVerifiedTip: lastCheckedUtcDay === undefined ? undefined : lastVerification,
      });
      const input = projectRefresh(state);

      for (const id of [repository, otherRepository]) {
        for (const ref of [main, next]) {
          assert.deepEqual(generated.receivePush(input, id, ref), reporterUpdate(() => receivePush(state, id, ref)));
          pushes++;
        }
      }

      for (const now of [unixSeconds(86_999), unixSeconds(87_000)]) {
        for (const lastSyncedTip of [undefined, currentTip]) {
          const published = lastSyncedTip === undefined
            ? { $tag: "noPublishedTip" }
            : { $tag: "published", sha: lastSyncedTip.value };
          for (const result of observationCases) {
            const observed = result.kind === "failed"
              ? { $tag: "tipCheckFailed" }
              : { $tag: "observedTip", sha: result.tip.value };
            assert.deepEqual(
              generated.recordTipCheck(input, timeValue(now), published, observed),
              reporterUpdate(() => recordTipCheck(state, now, lastSyncedTip, result)),
            );
            observations++;
          }
        }
      }
    }
  }
}

console.log(`Reporter and Buttermilk agree on ${pushes} pushes and ${observations} tip checks.`);

let completions = 0;
for (const requested of [4, Number.MAX_SAFE_INTEGER - 1, Number.MAX_SAFE_INTEGER]) {
  for (const completed of [2, requested]) {
    const state = createRefreshRequests({
      repositoryId: repository, requested: refreshRequest(requested), completed: refreshRequest(completed),
    });
    for (const value of new Set([0, completed, completed + 1, requested, Number.MAX_SAFE_INTEGER])) {
      if (!Number.isSafeInteger(value)) continue;
      const finished = refreshRequest(value);
      assert.deepEqual(generated.completeThrough(projectRefresh(state), BigInt(value)),
        projectRefresh(completeThrough(state, finished)));
      completions++;
    }
  }
}
console.log(`Reporter and Buttermilk agree on ${completions} refresh completions.`);
