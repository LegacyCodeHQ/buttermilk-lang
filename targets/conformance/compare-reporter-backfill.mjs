import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

// Generate backfill_pages.bm with buttermilk-ts before running this comparison.
// The first argument is the Reporter application root in the LegacyCode workspace.
const [reporterRoot, generated] = process.argv.slice(2);
if (!reporterRoot || !generated) {
  console.error("usage: node compare-reporter-backfill.mjs <reporter-app-root> <generated-backfill_pages.ts>");
  process.exit(2);
}

const { runBackfillPages } = await import(pathToFileURL(resolve(generated)));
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

function mock(scenario) {
  const effects = [];
  let nextRevision = 0;
  let durable = null;
  const makeLease = (next) => ({ revision: nextRevision++, next });
  const initial = makeLease(scenario.initiallyReady ? null : 1);
  durable = initial;
  const checkGuard = guard => assert.deepEqual(guard, durable);
  return {
    initial, effects,
    get durable() { return durable; },
    fetch(guard, index) {
      checkGuard(guard);
      assert.equal(guard.next, index);
      effects.push(["fetchCommitPage", guard, index]);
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
    repositoryId: repo, now: () => time, log() {}, logProgress() {}, sleep: unexpected,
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
      claim: async () => toReporter(ops.initial, scenario), mayRequest: async () => true, renew: async guard => guard,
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

function runBM(scenario, ops) {
  const result = runBackfillPages({
    fetchCommitPage(guard, url) {
      const result = ops.fetch(fromButtermilk(guard), indexOf(url));
      if (result === "page") return { $tag: "pageFetched", page: url };
      return { $tag: result === "tipUnavailable" ? "tipUnavailable" : "readStopped" };
    },
    saveCheckpoint(guard, page) {
      const lease = ops.save(fromButtermilk(guard), indexOf(page));
      return lease ? { $tag: "leaseSaved", updated: toButtermilk(lease, scenario) } : { $tag: "leaseRejected" };
    },
    recoverPinnedTip: guard => ops.recover(fromButtermilk(guard))
      ? { $tag: "tipRecovered", pin: "replacement" } : { $tag: "recoveryStopped" },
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
  if (scenario.size === 26) assert.equal(buttermilk.effects.length, 50);
  console.log("✓ " + scenario.name);
}
