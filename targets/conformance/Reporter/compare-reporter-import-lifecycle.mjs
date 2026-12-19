import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generatedPath] = process.argv.slice(2);
if (!reporterRoot || !generatedPath) {
  console.error("usage: node compare-reporter-import-lifecycle.mjs <reporter-app-root> <generated-import_lifecycle.ts>");
  process.exit(2);
}

const root = pathToFileURL(resolve(reporterRoot) + sep);
const { startImport } = await import(new URL("src/domain/backfill.ts", root));
const lifecycle = await import(new URL("src/domain/import-lifecycle.ts", root));
const { branchRef, commitSha, pageUrl } = await import(new URL("src/domain/git.ts", root));
const { installationId, importJobId, repositoryId } = await import(new URL("src/domain/ids.ts", root));
const { leaseIdNumber, revisionNumber, unixSeconds, utcDayNumber } = await import(new URL("src/domain/time.ts", root));
const generated = await import(pathToFileURL(resolve(generatedPath)));

const repository = repositoryId("42");
const installation = installationId("5");
const current = { repositoryId: repository, installationId: installation };
const first = pageUrl("https://api.github.com/repositories/42/commits?page=1");
const tip = commitSha("a".repeat(40));
const previousTip = commitSha("b".repeat(40));
const newTip = commitSha("c".repeat(40));
const scope = { repositoryId: repository, branch: branchRef("main"), tip, cutoff: unixSeconds(86_410), fromDay: utcDayNumber(1) };
const job = importJobId("14");
const oldJob = importJobId("13");
const replacement = importJobId("15");
const cleanup = importJobId("12");
const now = unixSeconds(86_420);
const lease = { id: leaseIdNumber(2), expiresAt: unixSeconds(now + 300) };
const commit = { sha: tip, committedAt: unixSeconds(86_401) };
const older = { sha: previousTip, committedAt: unixSeconds(86_400) };
const previousHistory = { tip: previousTip, cutoff: unixSeconds(86_403), history: [older] };

const time = value => ({ value: BigInt(value) });
const commits = input => input.map(({ sha, committedAt }) => ({ sha: sha.value, committedAt: BigInt(committedAt) }));
const cursor = url => url === undefined ? { $tag: "endOfPages" } : { $tag: "nextPage", url };
const mode = input => input.kind === "replacement" ? { $tag: "replacement" }
  : { $tag: "incremental", baseTip: input.baseTip.value, baseCutoff: time(input.baseCutoff) };

function project(state) {
  const { active, published, lease } = state;
  return {
    ownership: {
      repositoryId: state.repositoryId, lastLeaseId: BigInt(state.lastLeaseId), revision: BigInt(state.revision),
      lease: lease ? { $tag: "held", id: BigInt(lease.id), expiresAt: time(lease.expiresAt) } : { $tag: "noLease" },
    },
    active: active === undefined ? { $tag: "noActiveImport" } : {
      $tag: "running", jobId: active.id, progress: {
        scope: {
          repositoryId: active.checkpoint.scope.repositoryId, branch: active.checkpoint.scope.branch,
          tip: active.checkpoint.scope.tip.value, cutoff: time(active.checkpoint.scope.cutoff),
          history: active.checkpoint.scope.fromDay === undefined ? { $tag: "allHistory" }
            : { $tag: "sinceDay", day: time(active.checkpoint.scope.fromDay) },
        },
        next: cursor(active.checkpoint.next), savedPages: active.checkpoint.savedPages,
        staged: commits(active.checkpoint.staged), mode: mode(active.checkpoint.mode),
      },
    },
    published: published === undefined ? { $tag: "nothingPublished" } : {
      $tag: "publishedJob", jobId: published.id, history: {
        $tag: "published", tip: published.history.tip.value, cutoff: BigInt(published.history.cutoff),
        commits: commits(published.history.history),
      },
    },
    pendingCleanup: state.pendingCleanup,
  };
}

function write(state, run) {
  let next;
  try {
    next = run();
  } catch (error) {
    assert.ok(error instanceof RangeError);
    assert.equal(error.message, "Invalid Reporter revision");
    return { $tag: "revisionExhausted" };
  }
  return next === state ? { $tag: "unchanged" } : { $tag: "updated", state: project(next) };
}

const modes = [undefined, {
  kind: "incremental", baseTip: previousTip, baseCutoff: previousHistory.cutoff,
}, { kind: "incremental", baseTip: newTip, baseCutoff: previousHistory.cutoff }];
const activeImports = [
  undefined,
  ...modes.flatMap(fetch => [first, undefined].map(next => ({
    id: job, checkpoint: { ...startImport(scope, first, fetch), next, staged: [commit] },
  }))),
  { id: job, checkpoint: { ...startImport(scope, first), next: undefined, staged: [commit, { ...commit, committedAt: now }] } },
];
const publications = [
  undefined,
  { id: oldJob, history: previousHistory },
  { id: oldJob, history: { ...previousHistory, cutoff: scope.cutoff } },
  { id: job, history: previousHistory },
];
const recoveries = [{ kind: "unconfirmed" }, ...[tip, newTip].map(currentTip => ({ kind: "confirmedMissing", currentTip, firstUrl: first }))];
const sort = input => [...input].sort((a, b) => a.sha < b.sha ? -1 : a.sha > b.sha ? 1 : 0);

let cases = 0;
for (const active of activeImports) {
  for (const published of publications) {
    for (const revision of [revisionNumber(3), revisionNumber(Number.MAX_SAFE_INTEGER)]) {
      const state = { repositoryId: repository, lastLeaseId: lease.id, revision, lease, active, published, pendingCleanup: [cleanup, job] };
      const input = project(state);
      for (const guard of [
        { repositoryId: repository, leaseId: lease.id, revision },
        { repositoryId: repository, leaseId: lease.id, revision: revisionNumber(revision - 1) },
      ]) {
        const projectedGuard = { repositoryId: guard.repositoryId, leaseId: BigInt(guard.leaseId), revision: BigInt(guard.revision) };
        for (const asOf of [now, lease.expiresAt]) {
          for (const requested of [job, oldJob]) {
            let calls = 0;
            const result = generated.publish({ sort(input) { calls++; return sort(input); } }, input, projectedGuard, time(asOf), requested);
            assert.deepEqual(result, write(state, () => lifecycle.publish(state, guard, asOf, requested)));
            assert.equal(calls, Number(result.$tag === "updated"));
            cases++;
            for (const replacementJob of [replacement, job, cleanup, oldJob]) {
              for (const recovery of recoveries) {
                const observed = recovery.kind === "unconfirmed" ? { $tag: "unconfirmed" }
                  : { $tag: "confirmedMissing", tip: recovery.currentTip.value, firstUrl: recovery.firstUrl };
                assert.deepEqual(
                  generated.restartMissingTip(input, projectedGuard, time(asOf), requested, replacementJob, observed),
                  write(state, () => lifecycle.restartMissingTip(state, guard, asOf, requested, replacementJob, recovery)),
                );
                cases++;
              }
            }
          }
        }
      }

      for (const requested of [cleanup, job, oldJob, replacement]) {
        for (const remaining of [0, 1]) {
          assert.deepEqual(generated.finishCleanup(input, requested, BigInt(remaining)),
            project(lifecycle.finishCleanup(state, requested, remaining)));
          cases++;
        }
      }
      assert.deepEqual(generated.eligibleCleanupJobs(input), lifecycle.hourlyRepositoryWork(state, {
        monitoring: "monitored", refresh: { requested: 2, completed: 1 },
      }).cleanupJobs);
      cases++;

      for (const removal of [current, { ...current, installationId: installationId("7") },
        { ...current, repositoryId: repositoryId("70") }]) {
        const expected = lifecycle.disconnect(state, current, removal);
        assert.deepEqual(generated.disconnect(input, current, removal), expected === undefined ? { $tag: "retainRepository" } : {
          $tag: "disconnectRepository", state: project(expected.state),
          removedImport: expected.removedImport === undefined ? { $tag: "noJob" } : { $tag: "selected", jobId: expected.removedImport },
        });
        cases++;
      }
    }
  }
}

console.log(`Reporter and Buttermilk agree on ${cases} restart, publication, cleanup, and disconnection cases.`);
