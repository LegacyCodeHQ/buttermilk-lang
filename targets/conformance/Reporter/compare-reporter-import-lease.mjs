import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generatedPath] = process.argv.slice(2);
if (!reporterRoot || !generatedPath) {
  console.error("usage: node compare-reporter-import-lease.mjs <reporter-app-root> <generated-import_lease.ts>");
  process.exit(2);
}

const root = pathToFileURL(resolve(reporterRoot) + sep);
const { repositoryId, importJobId } = await import(new URL("src/domain/ids.ts", root));
const { claimLease, removeExpiredLease, renewForPage } = await import(new URL("src/domain/import-lifecycle.ts", root));
const { leaseIdNumber, revisionNumber, unixSeconds } = await import(new URL("src/domain/time.ts", root));
const generated = await import(pathToFileURL(resolve(generatedPath)));

const repository = repositoryId("9007199254740993");
const otherRepository = repositoryId("9007199254740992");
const revision = revisionNumber(2);
const pendingCleanup = [importJobId("31")];
const limit = Number.MAX_SAFE_INTEGER;
const timeValue = value => ({ value: BigInt(value) });

function projectState(state) {
  const { repositoryId, lease, lastLeaseId, revision } = state;
  return {
    repositoryId,
    lease: lease === undefined
      ? { $tag: "noLease" }
      : { $tag: "held", id: BigInt(lease.id), expiresAt: timeValue(lease.expiresAt) },
    lastLeaseId: BigInt(lastLeaseId),
    revision: BigInt(revision),
  };
}

function projectGuard({ repositoryId, revision, leaseId }) {
  return { repositoryId, revision: BigInt(revision), leaseId: BigInt(leaseId) };
}

function reporterUpdate(run) {
  let result;
  try {
    result = run();
  } catch (error) {
    assert.ok(error instanceof RangeError);
    if (error.message === "Invalid Reporter leaseId") return { $tag: "leaseIdOutsideRange" };
    assert.equal(error.message, "Invalid Reporter unixSeconds");
    return { $tag: "deadlineOutsideRange" };
  }
  if (result === undefined) return { $tag: "leaseUnavailable" };
  assert.equal(result.pendingCleanup, pendingCleanup);
  return { $tag: "accepted", state: projectState(result) };
}

const leaseAt = (id, expiry) => ({ id: leaseIdNumber(id), expiresAt: unixSeconds(expiry) });
const leases = [undefined, leaseAt(1, 300), leaseAt(2, limit - 200), leaseAt(2, limit)];
const times = [
  0, 239, 240, 241, 299, 300, 301,
  limit - 301, limit - 300, limit - 299,
  limit - 261, limit - 260, limit - 259, limit - 200,
  limit - 61, limit - 60, limit - 59, limit - 1, limit,
].map(unixSeconds);

let claims = 0;
let cleanups = 0;
let renewals = 0;
for (const lease of leases) {
  const heldId = lease?.id ?? leaseIdNumber(1);
  const guard = { repositoryId: repository, leaseId: heldId, revision };
  const guards = [
    guard,
    { ...guard, repositoryId: otherRepository },
    { ...guard, revision: revisionNumber(revision - 1) },
    { ...guard, revision: revisionNumber(revision + 1) },
    { ...guard, leaseId: leaseIdNumber(heldId - 1) },
    { ...guard, leaseId: leaseIdNumber(heldId + 1) },
  ];

  for (const lastLeaseId of [0, heldId, limit - 1, limit].map(leaseIdNumber)) {
    const state = { repositoryId: repository, lastLeaseId, revision, lease, pendingCleanup };
    const input = projectState(state);
    for (const now of times) {
      const context = `lease ${lease?.id}/${lease?.expiresAt}, last ID ${lastLeaseId}, time ${now}`;
      assert.deepEqual(generated.claimLease(input, timeValue(now)), reporterUpdate(() => claimLease(state, now)), context);
      claims++;

      const cleared = removeExpiredLease(state, now);
      assert.equal(cleared.pendingCleanup, pendingCleanup);
      assert.deepEqual(generated.removeExpiredLease(input, timeValue(now)), projectState(cleared), context);
      cleanups++;

      for (const guard of guards) {
        assert.deepEqual(
          generated.renewForPage(input, projectGuard(guard), timeValue(now)),
          reporterUpdate(() => renewForPage(state, guard, now)),
          `${context}, guard ${guard.repositoryId}/${guard.leaseId}/${guard.revision}`,
        );
        renewals++;
      }
    }
  }
}

console.log(`Reporter and Buttermilk agree on ${claims} lease claims, ${cleanups} expiry cleanups, and ${renewals} renewal decisions.`);
