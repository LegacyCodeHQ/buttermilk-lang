import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generated] = process.argv.slice(2);
if (!reporterRoot || !generated) {
  console.error("usage: node compare-reporter-daily-counts.mjs <reporter-app-root> <generated-read_activity.ts>");
  process.exit(2);
}

const { readPublishedActivity } = await import(pathToFileURL(resolve(generated)));
const root = pathToFileURL(resolve(reporterRoot) + sep);
const { activityWindow, readActivity: reporterReadActivity } = await import(new URL("src/domain/backfill.ts", root));
const { commitSha } = await import(new URL("src/domain/git.ts", root));
const { unixSeconds } = await import(new URL("src/domain/time.ts", root));

const daySeconds = 86_400;
const [tip, otherTip, firstSha, secondSha] = ["a", "b", "c", "d"].map(digit => commitSha(digit.repeat(40)));

function projectPublication(publication) {
  return {
    tip: publication.tip.value,
    cutoff: BigInt(publication.cutoff),
    commits: publication.history.map(commit => ({ sha: commit.sha.value, committedAt: BigInt(commit.committedAt) })),
  };
}

function projectVerification(verification) {
  return verification === undefined
    ? { $tag: "unverified" }
    : { $tag: "verified", tip: verification.tip.value, checkedAt: BigInt(verification.checkedAt) };
}

function projectActivity(activity) {
  assert.equal(activity.status, "available");
  return {
    verifiedThrough: BigInt(activity.verifiedThrough),
    dailyCounts: activity.dailyCounts.map(({ day, count }) => ({
      day: { value: BigInt(day) },
      count: BigInt(count),
    })),
  };
}

function* histories(rows) {
  yield [];
  for (const first of rows) {
    yield [first];
    for (const second of rows) yield [first, second];
  }
}

let checked = 0;
for (const timestamp of [0, 86_401, 87 * daySeconds + 1, Number.MAX_SAFE_INTEGER]) {
  const now = unixSeconds(timestamp);
  const { startDay, endDay } = activityWindow(now);
  const start = startDay * daySeconds;
  const end = endDay * daySeconds;
  const candidates = [
    [firstSha, start - 1],
    [firstSha, start],
    [firstSha, end],
    [firstSha, now],
    [firstSha, now + 1],
    [secondSha, now],
    [secondSha, end + daySeconds],
  ].filter(([, seconds]) => seconds >= 0 && Number.isSafeInteger(seconds));
  const rows = candidates.map(([sha, seconds]) => ({ sha, committedAt: unixSeconds(seconds) }));
  const cutoffs = new Set([unixSeconds(Math.max(0, start)), unixSeconds(Math.max(0, now - 1)), now]);
  const verifications = [
    undefined,
    { tip: otherTip, checkedAt: now },
    { tip, checkedAt: unixSeconds(Math.max(0, now - 1)) },
    { tip, checkedAt: now },
  ];

  for (const verification of verifications) {
    function compare(publication) {
      const actual = readPublishedActivity({ value: BigInt(now) }, projectPublication(publication), projectVerification(verification));
      const expected = reporterReadActivity(now, publication, verification);
      assert.deepEqual(actual, projectActivity(expected), `timestamp ${now}, case ${checked + 1}`);
      checked++;
    }

    for (const cutoff of cutoffs) {
      for (const history of histories(rows)) compare({ tip, cutoff, history });
    }
  }
}

console.log(`Reporter and Buttermilk agree on ${checked} published activity results.`);
