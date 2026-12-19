import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generatedPath] = process.argv.slice(2);
if (!reporterRoot || !generatedPath) {
  console.error("usage: node compare-reporter-import-checkpoint.mjs <reporter-app-root> <generated-import_checkpoint.ts>");
  process.exit(2);
}

const root = pathToFileURL(resolve(reporterRoot) + sep);
const { pinScope, validatePage, startImport } = await import(new URL("src/domain/backfill.ts", root));
const { saveImportPage, startJob } = await import(new URL("src/domain/import-lifecycle.ts", root));
const { branchRef, commitSha, pageUrl } = await import(new URL("src/domain/git.ts", root));
const { importJobId, repositoryId } = await import(new URL("src/domain/ids.ts", root));
const { leaseIdNumber, revisionNumber, unixSeconds, utcDayNumber } = await import(new URL("src/domain/time.ts", root));
const generated = await import(pathToFileURL(resolve(generatedPath)));

const repository = repositoryId("9007199254740993");
const otherRepository = repositoryId("9007199254740992");
const main = branchRef("main");
const other = branchRef("other");
const tip = commitSha("a".repeat(40));
const otherTip = commitSha("b".repeat(40));
const now = unixSeconds(86_410);
const first = pageUrl("https://api.github.com/repositories/42/commits?page=1");
const second = pageUrl("https://api.github.com/repositories/42/commits?page=2");
const third = pageUrl("https://api.github.com/repositories/42/commits?page=3");
const job = importJobId("14");

const time = value => ({ value: BigInt(value) });
const history = fromDay => fromDay === undefined
  ? { $tag: "allHistory" }
  : { $tag: "sinceDay", day: time(fromDay) };
const scopeValue = scope => ({
  repositoryId: scope.repositoryId, branch: scope.branch, tip: scope.tip.value,
  cutoff: time(scope.cutoff), history: history(scope.fromDay),
});
const commitsValue = commits => commits.map(({ sha, committedAt }) => ({ sha: sha.value, committedAt: BigInt(committedAt) }));
const cursor = url => url === undefined ? { $tag: "endOfPages" } : { $tag: "nextPage", url };
const pageValue = page => page === undefined ? { $tag: "noPage" } : {
  $tag: "observedPage", page: { scope: scopeValue(page.scope), url: page.url, commits: commitsValue(page.commits), next: cursor(page.next) },
};
const modeValue = mode => mode?.kind === "incremental"
  ? { $tag: "incremental", baseTip: mode.baseTip.value, baseCutoff: time(mode.baseCutoff) }
  : { $tag: "replacement" };
const activeValue = active => active === undefined ? { $tag: "noActiveImport" } : {
  $tag: "running", jobId: active.id, progress: {
    scope: scopeValue(active.checkpoint.scope), next: cursor(active.checkpoint.next),
    savedPages: active.checkpoint.savedPages, staged: commitsValue(active.checkpoint.staged), mode: modeValue(active.checkpoint.mode),
  },
};
const stateValue = state => ({
  ownership: {
    repositoryId: state.repositoryId, lastLeaseId: BigInt(state.lastLeaseId), revision: BigInt(state.revision),
    lease: state.lease ? { $tag: "held", id: BigInt(state.lease.id), expiresAt: time(state.lease.expiresAt) } : { $tag: "noLease" },
  },
  active: activeValue(state.active),
});
const guardValue = guard => ({ repositoryId: guard.repositoryId, leaseId: BigInt(guard.leaseId), revision: BigInt(guard.revision) });

function expectedWrite(state, run) {
  let result;
  try {
    result = run();
  } catch (error) {
    assert.ok(error instanceof RangeError);
    assert.equal(error.message, "Invalid Reporter revision");
    return { $tag: "revisionOutsideRange" };
  }
  return result === undefined || result === state
    ? { $tag: "importUnchanged" }
    : { $tag: "importUpdated", state: stateValue(result) };
}

let cases = 0;
for (const branch of [{ kind: "default" }, { kind: "specific", ref: other }]) {
  for (const historyMode of [{ kind: "full" }, { kind: "fromDay", day: utcDayNumber(1) }]) {
    for (const lookup of [{ kind: "pinned", tip }, { kind: "confirmedEmpty" }, { kind: "unavailable" }]) {
      const expected = pinScope({ branch, history: historyMode }, repository, main, lookup, now);
      const result = generated.pinScope(
        branch.kind === "default" ? { $tag: "defaultBranch" } : { $tag: "specificBranch", ref: branch.ref },
        history(historyMode.day), repository, main,
        lookup.kind === "pinned" ? { $tag: "pinnedTip", sha: tip.value }
          : { $tag: lookup.kind === "unavailable" ? "unavailableTip" : "confirmedEmptyBranch" },
        time(now),
      );
      assert.deepEqual(result, expected.kind === "pinned"
        ? { $tag: "scopePinned", scope: scopeValue(expected.scope) }
        : { $tag: expected.kind });
      cases++;
    }
  }
}

const scope = { repositoryId: repository, branch: main, tip, cutoff: now, fromDay: utcDayNumber(1) };
const commit = { sha: tip, committedAt: unixSeconds(86_400) };
const alternative = { sha: otherTip, committedAt: unixSeconds(86_401) };
for (const entries of [[], [commit], [commit, alternative], [commit, { sha: tip }], [{ committedAt: now }, commit]]) {
  for (const continuation of [{ kind: "invalid" }, { kind: "lastPage" }, { kind: "nextPage", url: second }]) {
    const observations = entries.map(entry => entry.sha && entry.committedAt !== undefined
      ? { $tag: "validCommit", commit: commitsValue([entry])[0] }
      : { $tag: "invalidCommit" });
    const link = continuation.kind === "nextPage" ? { $tag: "morePages", url: continuation.url }
      : { $tag: continuation.kind === "invalid" ? "invalidContinuation" : "lastPage" };
    assert.deepEqual(
      generated.validatePage(scopeValue(scope), first, observations, link),
      pageValue(validatePage(scope, first, entries, continuation)),
    );
    cases++;
  }
}

const leaseId = leaseIdNumber(2);
const lease = { id: leaseId, expiresAt: unixSeconds(now + 300) };
const modes = [undefined, { kind: "incremental", baseTip: otherTip, baseCutoff: unixSeconds(86_400) }];
const checkpoint = { ...startImport(scope, second, modes[1]), savedPages: [first], staged: [commit] };
const validPage = { scope, url: second, commits: [alternative] };
const responses = [
  undefined, validPage, { ...validPage, next: third }, { ...validPage, next: second },
  { ...validPage, next: first }, { ...validPage, url: first },
  ...[
    { repositoryId: otherRepository }, { branch: other }, { tip: otherTip },
    { cutoff: unixSeconds(now - 1) }, { cutoff: unixSeconds(now + 1) },
    { fromDay: undefined }, { fromDay: utcDayNumber(0) }, { fromDay: utcDayNumber(2) },
  ].map(change => ({ ...validPage, scope: { ...scope, ...change } })),
];

for (const revision of [revisionNumber(3), revisionNumber(Number.MAX_SAFE_INTEGER)]) {
  for (const held of [undefined, lease]) {
    for (const active of [undefined, { id: job, checkpoint }, { id: job, checkpoint: { ...checkpoint, next: undefined } }]) {
      const state = { repositoryId: repository, lastLeaseId: leaseId, revision, lease: held, active, pendingCleanup: [] };
      const current = { repositoryId: repository, leaseId, revision };
      const guards = [current, { ...current, repositoryId: otherRepository }, { ...current, leaseId: leaseIdNumber(1) },
        { ...current, revision: revisionNumber(revision - 1) }];
      for (const guard of guards) {
        for (const asOf of [now, lease.expiresAt]) {
          const input = [stateValue(state), guardValue(guard), time(asOf)];
          for (const selectedScope of [scope, { ...scope, repositoryId: otherRepository }]) {
            for (const mode of modes) {
              assert.deepEqual(
                generated.startJob(...input, job, scopeValue(selectedScope), first, modeValue(mode)),
                expectedWrite(state, () => startJob(state, guard, asOf, job, selectedScope, first, mode)),
              );
              cases++;
            }
          }
          for (const response of responses) {
            assert.deepEqual(
              generated.saveImportPage(...input, pageValue(response)),
              expectedWrite(state, () => saveImportPage(state, guard, asOf, response)),
            );
            cases++;
          }
        }
      }
    }
  }
}

console.log(`Reporter and Buttermilk agree on ${cases} scope, page validation, and checkpoint cases.`);
