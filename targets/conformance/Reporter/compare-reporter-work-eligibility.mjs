import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generatedPath] = process.argv.slice(2);
if (!reporterRoot || !generatedPath) {
  console.error("usage: node compare-reporter-work-eligibility.mjs <reporter-app-root> <generated-work_eligibility.ts>");
  process.exit(2);
}

const root = pathToFileURL(resolve(reporterRoot) + sep);
const { dailyCheckDue } = await import(new URL("src/domain/refresh/schedule.ts", root));
const { createRefreshRequests } = await import(new URL("src/domain/refresh/state.ts", root));
const { queueDisposition } = await import(new URL("src/domain/import-lifecycle.ts", root));
const { repositoryId } = await import(new URL("src/domain/ids.ts", root));
const { leaseIdNumber, refreshRequest, unixSeconds, utcDayNumber, revisionNumber } = await import(new URL("src/domain/time.ts", root));
const generated = await import(pathToFileURL(resolve(generatedPath)));

const repository = repositoryId("42");
const checked = day => day === undefined ? { $tag: "noCheck" } : { $tag: "checkedOn", day: { value: BigInt(day) } };
const times = [599, 600, 601, 86999, 87000].map(unixSeconds);
const id = leaseIdNumber(1);
let cases = 0;

for (const requested of [1, 2, Number.MAX_SAFE_INTEGER].map(refreshRequest)) {
  for (const completed of [0, 2, Number.MAX_SAFE_INTEGER].map(refreshRequest)) {
    for (const day of [undefined, utcDayNumber(0), utcDayNumber(1)]) {
      const refresh = {
        repositoryId: repository, branch: { $tag: "noTrackedBranch" }, requested: BigInt(requested), completed: BigInt(completed),
        checked: checked(day), verification: { $tag: "noVerification" },
      };
      const counters = () => createRefreshRequests({ requested, completed, lastCheckedUtcDay: day });
      let valid = true;
      try { counters(); } catch (error) {
        assert.ok(error instanceof RangeError);
        valid = false;
      }
      assert.deepEqual(generated.validateRefreshCounters(refresh), { $tag: valid ? "validRefreshCounters" : "completedExceedsRequested" });
      cases++;
      if (!valid) continue;

      for (const asOf of times) {
        const now = { value: BigInt(asOf) };
        for (const published of [false, true]) {
          for (const monitoring of ["monitored", "unmonitored"]) {
            for (const allowed of [false, true]) {
              for (const expiry of [undefined, asOf, unixSeconds(asOf + 1)]) {
                const lease = expiry === undefined ? undefined : { id, expiresAt: expiry };
                const leaseInput = lease ? { $tag: "held", id: BigInt(id), expiresAt: { value: BigInt(expiry) } } : { $tag: "noLease" };
                const publication = { $tag: published ? "hasPublication" : "notPublished" };
                const ready = (expiry === undefined || expiry <= asOf) && monitoring === "monitored" && allowed;
                const work = !ready ? "noWorkDue" : completed < requested ? "refreshDue"
                  : published && dailyCheckDue(day, asOf) ? "tipCheckDue" : "noWorkDue";
                assert.deepEqual(
                  generated.workEligibility(refresh, publication, { $tag: monitoring },
                    { $tag: allowed ? "requestsAllowed" : "requestsBlocked" }, leaseInput, now),
                  { $tag: work },
                );
                const repo = { monitoring, refresh: counters() };
                const state = { repositoryId: repository, lastLeaseId: id, revision: revisionNumber(1), lease, published: published ? {} : undefined, pendingCleanup: [] };
                const queue = queueDisposition({ kind: "beforeClaim", repo, state, now: asOf });
                assert.deepEqual(generated.firstBackfillBeforeClaim(refresh, publication, { $tag: monitoring }, leaseInput, now),
                  { $tag: queue === "keepUnacknowledged" ? "retainQueueDelivery" : "noFirstBackfillPending" });
                cases += 2;
              }
            }
          }
        }
      }
    }
  }
}
console.log(`Reporter and Buttermilk agree on ${cases} work eligibility and counter cases.`);
