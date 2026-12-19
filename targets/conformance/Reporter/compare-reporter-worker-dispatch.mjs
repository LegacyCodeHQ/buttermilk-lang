import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generatedPath] = process.argv.slice(2);
if (!reporterRoot || !generatedPath) {
  console.error("usage: node compare-reporter-worker-dispatch.mjs <reporter-app-root> <generated-worker_dispatch.ts>");
  process.exit(2);
}

const root = pathToFileURL(resolve(reporterRoot) + sep);
const { sameScope } = await import(new URL("src/domain/backfill.ts", root));
const { branchRef, commitSha } = await import(new URL("src/domain/git.ts", root));
const { repositoryId } = await import(new URL("src/domain/ids.ts", root));
const { unixSeconds, utcDayNumber } = await import(new URL("src/domain/time.ts", root));
const generated = await import(pathToFileURL(resolve(generatedPath)));

const now = unixSeconds(86_410);
const a = commitSha("a".repeat(40));
const b = commitSha("b".repeat(40));
const pinned = { repositoryId: repositoryId("42"), branch: branchRef("main"), tip: b, cutoff: now, fromDay: utcDayNumber(1) };
const scope = input => ({
  repositoryId: input.repositoryId, branch: input.branch, tip: input.tip.value, cutoff: { value: BigInt(input.cutoff) },
  history: input.fromDay === undefined ? { $tag: "allHistory" } : { $tag: "sinceDay", day: { value: BigInt(input.fromDay) } },
});

let cases = 0;
for (const work of ["tipCheck", "refresh"]) {
  for (const previous of [undefined, pinned, { ...pinned, cutoff: unixSeconds(now - 1), tip: a },
    { ...pinned, branch: branchRef("develop") }, { ...pinned, fromDay: undefined }]) {
    const settingsMatch = previous && sameScope({ ...pinned, tip: previous.tip, cutoff: previous.cutoff }, previous);
    const expected = work === "tipCheck" || (settingsMatch && previous.tip.value === pinned.tip.value)
      ? { $tag: "recordTip" }
      : settingsMatch ? { $tag: "comparePublished", tip: previous.tip.value } : { $tag: "startFullHistory" };
    assert.deepEqual(generated.afterPin({ $tag: work }, scope(pinned), previous === undefined
      ? { $tag: "noPriorScope" } : { $tag: "publishedScope", scope: scope(previous) }), expected);
    cases++;
  }
}

for (const [input, expected] of [["claimUnavailable", "acknowledgeClaim"], ["leaseWithoutJob", "resolveInitialTip"], ["leaseWithJob", "resumeCheckpoint"]]) {
  assert.deepEqual(generated.afterClaim({ $tag: input }), { $tag: expected });
  cases++;
}

for (const reader of ["initialReader", "replacementReader"]) {
  for (const [failure, action] of [["rateLimited", "recordPause"], ["transientRead", "waitToRetry"],
    ["tokenRejected", reader === "initialReader" ? "requestReplacement" : "stopRead"], ["otherReadFailure", "stopRead"]]) {
    assert.deepEqual(generated.afterReadFailure({ $tag: reader }, { $tag: failure }), { $tag: action });
    cases++;
  }
}

for (const base of ["replacementHistory", "incrementalHistory"]) {
  for (const [page, action] of [["fetchedPage", "saveFetchedPage"], ["stoppedBeforePage", "acknowledgePage"],
    ["missingPinnedTip", base === "replacementHistory" ? "recoverMissingTip" : "acknowledgePage"]]) {
    assert.deepEqual(generated.afterPage({ $tag: base }, { $tag: page }), { $tag: action });
    cases++;
  }
}

for (const status of ["durableProgress", "noWork", "invalidTask", "exhaustedDelivery", "retryImport", "unexpectedFailure"]) {
  const expected = status === "retryImport" || status === "unexpectedFailure"
    ? { $tag: "retryDelivery", delaySeconds: 300 } : { $tag: "acknowledgeDelivery" };
  assert.deepEqual(generated.afterDelivery({ $tag: status }), expected);
  cases++;
}
console.log(`Verified ${cases} Reporter Worker dispatch decisions.`);
