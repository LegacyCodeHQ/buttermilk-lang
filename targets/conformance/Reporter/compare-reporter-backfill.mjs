import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

// Generate backfill_pages.bm with buttermilk-ts before running this comparison.
// The first argument is the Reporter application root in the LegacyCode workspace.
const [reporterRoot, generated, generatedRetry] = process.argv.slice(2);
if (!reporterRoot || !generated) {
  console.error("usage: node compare-reporter-backfill.mjs <reporter-app-root> <generated-backfill_pages.ts> [generated-page_retry.ts]");
  process.exit(2);
}

const { runBackfillPages } = await import(pathToFileURL(resolve(generated)));
const fetchPageWithRetry = generatedRetry
  ? (await import(pathToFileURL(resolve(generatedRetry)))).fetchPageWithRetry
  : undefined;
const root = pathToFileURL(resolve(reporterRoot) + sep);
const { runFirstBackfill } = await import(new URL("src/application/first-backfill-runner.ts", root));
const { branchRef, commitSha, pageUrl, repositoryName } = await import(new URL("src/domain/git.ts", root));
const { unixSeconds, leaseIdNumber, refreshRequest, revisionNumber } = await import(new URL("src/domain/time.ts", root));
const { repositoryId, installationId, importJobId } = await import(new URL("src/domain/ids.ts", root));
const repo = repositoryId("42");
const time = unixSeconds(100);
const scope = { repositoryId: repo, branch: branchRef("main"), tip: commitSha("a".repeat(40)), cutoff: time };
const urlFor = index => pageUrl("https://api.github.com/repos/org/repo/commits?page=" + index);
const unexpected = async () => assert.fail("unexpected call outside the resumed page loop");

const scenarios = [
  { name: "exhausts 25-page delivery budget", size: 26 },
  { name: "publishes after the second saved page", size: 2 },
  { name: "stops reading and keeps the last saved checkpoint", size: 3, failAt: 2, failure: "permissionDenied" },
  { name: "reports a rejected save", size: 3, rejectSaveAt: 1 },
  { name: "recovers a missing pin and uses the restarted lease", size: 3, failAt: 1, failure: "tipUnavailable", recover: true },
  { name: "reports a rejected restart", size: 3, failAt: 1, failure: "tipUnavailable", recover: true, rejectRestart: true },
  { name: "stops after a failed pin recovery", size: 3, failAt: 1, failure: "tipUnavailable" },
  { name: "does not recover an incremental import", size: 3, failAt: 1, failure: "tipUnavailable", incremental: true },
  { name: "reports a rejected publication", size: 2, rejectPublish: true },
  { name: "publishes an already-ready checkpoint", size: 2, initiallyReady: true },
];

if (fetchPageWithRetry) {
  scenarios.push(
    { name: "fetches the same page after a five-second wait", size: 2, transientCount: 1, expectedWaits: [5] },
    { name: "fetches the same page after both retry waits", size: 2, transientCount: 2, expectedWaits: [5, 30] },
    { name: "keeps the saved checkpoint after three transient failures", size: 2, transientCount: 3, expectedWaits: [5, 30] },
    { name: "stops on a non-transient failure after waiting once", size: 2, transientCount: 1,
      failAt: 2, failure: "permissionDenied", expectedWaits: [5] },
    { name: "clock rollback waits again without spending a fetch", size: 2, transientCount: 3,
      rollBackOnWake: true, rollBackOnSecondFailure: true,
      expectedWaits: [5, 2, 31], expectedFetchTimes: [100, 100, 105, 135] },
    { name: "blocked access skips the first fetch", size: 2, blockAt: 100,
      expectedGuardStop: "checkInstallationAccess" },
    { name: "rejected renewal skips the first fetch", size: 2, rejectRenewalAt: 100,
      expectedGuardStop: "renewLease" },
    { name: "checks access again after waiting and keeps page 2", size: 2, transientCount: 1, blockAt: 105,
      expectedWaits: [5], expectedGuardStop: "checkInstallationAccess" },
    { name: "renews the lease again after waiting and keeps page 2", size: 2, transientCount: 1, rejectRenewalAt: 105,
      expectedWaits: [5], expectedGuardStop: "renewLease" },
  );
}

function mock(scenario) {
  const effects = [];
  let now = time;
  let transientRemaining = scenario.transientCount ?? 0;
  let rolledBackOnWake = false;
  const fetchTimes = [];
  let nextRevision = 0;
  let durable = null;
  const makeLease = (next) => ({ revision: nextRevision++, next });
  const initial = makeLease(scenario.initiallyReady ? null : 1);
  durable = initial;
  const checkGuard = guard => assert.deepEqual(guard, durable);
  return {
    initial, effects, fetchTimes,
    get durable() { return durable; },
    get time() { return now; },
    mayRequest(id, at) {
      assert.equal(id, installationId("8"));
      assert.equal(at, now);
      const allowed = at !== scenario.blockAt;
      if (fetchPageWithRetry) effects.push(["checkInstallationAccess", at, allowed]);
      return allowed;
    },
    renew(guard, at) {
      checkGuard(guard);
      assert.equal(at, now);
      const renewed = at !== scenario.rejectRenewalAt;
      if (fetchPageWithRetry) effects.push(["renewLease", at, guard, renewed]);
      return renewed;
    },
    sleep(seconds) {
      effects.push(["wait", now, seconds]);
      if (scenario.rollBackOnWake && !rolledBackOnWake) {
        now = unixSeconds(now + seconds - 2);
        rolledBackOnWake = true;
      } else {
        now = unixSeconds(now + seconds);
      }
    },
    fetch(guard, index) {
      checkGuard(guard);
      assert.equal(guard.next, index);
      effects.push(["fetchCommitPage", guard, index]);
      fetchTimes.push(now);
      if (index === 2 && transientRemaining > 0) {
        transientRemaining--;
        if (scenario.rollBackOnSecondFailure && transientRemaining === 1) now = unixSeconds(now - 1);
        return "transient";
      }
      return index === scenario.failAt ? scenario.failure : "page";
    },
    save(guard, index) {
      checkGuard(guard);
      effects.push(["saveCheckpoint", guard, index]);
      if (index === scenario.rejectSaveAt) return undefined;
      return durable = makeLease(index < scenario.size ? index + 1 : null);
    },
    recover(guard) {
      checkGuard(guard);
      effects.push(["recoverPinnedTip", guard]);
      return scenario.recover;
    },
    restart(guard) {
      checkGuard(guard);
      effects.push(["restartImport", guard]);
      if (scenario.rejectRestart) return undefined;
      return durable = makeLease(2);
    },
    publish(guard) {
      checkGuard(guard);
      assert.equal(guard.next, null);
      effects.push(["publishImport", guard]);
      return !scenario.rejectPublish;
    },
  };
}

const indexOf = url => Number(new URL(url).searchParams.get("page"));
const fromReporter = lease => ({ revision: lease.revision, next: lease.job.checkpoint.kind === "paging" ? indexOf(lease.job.checkpoint.next) : null });
const toReporter = (lease, scenario) => ({
  repositoryId: repo, installationId: installationId("8"), fullName: repositoryName("org/sample"),
  expiresAt: unixSeconds(400), leaseId: leaseIdNumber(1), revision: revisionNumber(lease.revision),
  settings: { branch: { kind: "default" }, history: { kind: "full" } }, work: { kind: "refresh", request: refreshRequest(1) },
  job: { id: importJobId("1"), scope, ...(scenario.incremental ? { baseTip: scope.tip } : {}),
    checkpoint: lease.next === null ? { kind: "readyToPublish" } : { kind: "paging", next: urlFor(lease.next) } },
});
const fromButtermilk = lease => ({ revision: Number(lease.snapshot), next: lease.checkpoint.$tag === "paging" ? indexOf(lease.checkpoint.next) : null });
const toButtermilk = (lease, scenario) => ({
  snapshot: String(lease.revision), checkpoint: lease.next === null ? { $tag: "readyToPublish" } : { $tag: "paging", next: urlFor(lease.next) },
  base: { $tag: scenario.incremental ? "incrementalHistory" : "fullHistory" },
});

async function runReporter(scenario, ops) {
  const result = await runFirstBackfill({
    repositoryId: repo, now: () => ops.time, log() {}, logProgress() {}, sleep: async seconds => ops.sleep(seconds),
    github: async () => ({
      resolve: unexpected, compare: unexpected,
      page: async (guard, currentScope, url) => {
        const result = ops.fetch(fromReporter(guard), indexOf(url));
        return result === "page" ? { kind: "page", page: { scope: currentScope, url, commits: [] } } : { kind: result };
      },
      recover: async guard => ops.recover(fromReporter(guard))
        ? { kind: "pinned", scope, firstUrl: urlFor(2) } : { kind: "tipUnavailable" },
    }),
    store: {
      claim: async () => toReporter(ops.initial, scenario),
      mayRequest: async (id, at) => ops.mayRequest(id, at),
      renew: async (guard, at) => ops.renew(fromReporter(guard), at) ? guard : undefined,
      start: unexpected, observeTip: unexpected, pause: unexpected,
      save: async (guard, _, page) => {
        const lease = ops.save(fromReporter(guard), indexOf(page.url));
        return lease && toReporter(lease, scenario);
      },
      restart: async guard => {
        const lease = ops.restart(fromReporter(guard));
        return lease && toReporter(lease, scenario);
      },
      publish: async guard => ops.publish(fromReporter(guard)),
    },
  });
  if (result.kind === "acknowledge") return "acknowledge";
  assert.equal(result.cause.reason, "guardRejected");
  const disposition = { saveCheckpoint: "retrySave", restartImport: "retryRestart", publishImport: "retryPublish" }[result.cause.operation];
  assert.ok(disposition, `unexpected retry for ${result.cause.operation}`);
  return disposition;
}

function fetchOnce(ops, guard, url) {
  const result = ops.fetch(guard, indexOf(url));
  if (result === "page") return { $tag: "pageFetched", page: url };
  if (result === "transient") return { $tag: "transientFailure", observedAt: BigInt(ops.time) };
  return { $tag: result === "tipUnavailable" ? "tipUnavailable" : "readStopped" };
}

function fetchForBackfill(ops, guard, url) {
  if (!fetchPageWithRetry) return fetchOnce(ops, guard, url);
  let attempts = 0;
  const response = fetchPageWithRetry({
    mayRequest(attempt) {
      assert.equal(attempt.index, attempts);
      return { $tag: ops.mayRequest(installationId("8"), ops.time) ? "allowed" : "blocked" };
    },
    renewLease(attempt) {
      assert.equal(attempt.index, attempts);
      return { $tag: ops.renew(guard, ops.time) ? "renewed" : "rejected" };
    },
    fetchOnce(attempt) {
      assert.equal(attempt.url, url);
      assert.equal(attempt.index, attempts++);
      assert.equal(attempt.observedAt, BigInt(ops.time));
      assert.ok(attempt.observedAt >= attempt.deadline);
      return fetchOnce(ops, guard, attempt.url);
    },
    awaitDeadline(deadline) {
      while (BigInt(ops.time) < deadline) ops.sleep(Number(deadline - BigInt(ops.time)));
      return BigInt(ops.time);
    },
  }, url, BigInt(Math.floor(time / 3600)), BigInt(ops.time));
  if (response.$tag === "deadlineOutsideRange") throw new RangeError("Invalid Reporter unixSeconds");
  switch (response.$tag) {
    case "transientFailure":
    case "installationBlocked":
    case "renewalRejected":
      return { $tag: "readStopped" };
    default:
      return response;
  }
}

function runBM(scenario, ops) {
  const result = runBackfillPages({
    fetchCommitPage(guard, url) {
      return fetchForBackfill(ops, fromButtermilk(guard), url);
    },
    saveCheckpoint(guard, page) {
      const lease = ops.save(fromButtermilk(guard), indexOf(page));
      return lease ? { $tag: "leaseSaved", updated: toButtermilk(lease, scenario) } : { $tag: "leaseRejected" };
    },
    recoverPinnedTip(guard) {
      const lease = fromButtermilk(guard);
      // Recovery still runs in the host adapter, including its request guards.
      if (fetchPageWithRetry && (!ops.mayRequest(installationId("8"), ops.time) || !ops.renew(lease, ops.time))) {
        return { $tag: "recoveryStopped" };
      }
      return ops.recover(lease) ? { $tag: "tipRecovered", pin: "replacement" } : { $tag: "recoveryStopped" };
    },
    restartImport(guard, pin) {
      assert.equal(pin, "replacement");
      const lease = ops.restart(fromButtermilk(guard));
      return lease ? { $tag: "leaseSaved", updated: toButtermilk(lease, scenario) } : { $tag: "leaseRejected" };
    },
    publishImport: guard => ({ $tag: ops.publish(fromButtermilk(guard)) ? "published" : "publishRejected" }),
  }, toButtermilk(ops.initial, scenario), 25);
  return result.$tag;
}

for (const scenario of scenarios) {
  const reporter = mock(scenario);
  const buttermilk = mock(scenario);
  const expected = await runReporter(scenario, reporter);
  const actual = runBM(scenario, buttermilk);
  assert.deepEqual({ effects: buttermilk.effects, durable: buttermilk.durable, actual },
    { effects: reporter.effects, durable: reporter.durable, actual: expected }, scenario.name);
  if (scenario.size === 26) {
    assert.equal(buttermilk.effects.filter(([operation]) => operation === "fetchCommitPage").length, 25);
    assert.equal(buttermilk.effects.filter(([operation]) => operation === "saveCheckpoint").length, 25);
  }
  if (scenario.expectedGuardStop) {
    assert.equal(buttermilk.effects.at(-1)[0], scenario.expectedGuardStop);
    assert.equal(buttermilk.effects.at(-1).at(-1), false);
    assert.deepEqual(buttermilk.durable,
      scenario.transientCount ? { revision: 1, next: 2 } : { revision: 0, next: 1 });
  }
  if (scenario.expectedFetchTimes) {
    assert.deepEqual(buttermilk.fetchTimes, scenario.expectedFetchTimes);
    assert.deepEqual(reporter.fetchTimes, scenario.expectedFetchTimes);
  }
  if (scenario.expectedWaits) {
    assert.deepEqual(buttermilk.effects.filter(([operation]) => operation === "wait").map(([, , duration]) => duration),
      scenario.expectedWaits);
    if (scenario.transientCount === 3 || scenario.failAt === 2) {
      assert.deepEqual(buttermilk.durable, { revision: 1, next: 2 });
    }
  }
  console.log("✓ " + scenario.name);
}
