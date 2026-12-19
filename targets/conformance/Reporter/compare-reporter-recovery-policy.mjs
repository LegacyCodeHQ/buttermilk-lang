import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generatedPath] = process.argv.slice(2);
if (!reporterRoot || !generatedPath) {
  console.error("usage: node compare-reporter-recovery-policy.mjs <reporter-app-root> <generated-recovery_policy.ts>");
  process.exit(2);
}

const root = pathToFileURL(resolve(reporterRoot) + sep);
const reporter = await import(new URL("src/domain/recovery-policy.ts", root));
const { installationId } = await import(new URL("src/domain/ids.ts", root));
const { durationSeconds, hourlySlot, unixSeconds } = await import(new URL("src/domain/time.ts", root));
const generated = await import(pathToFileURL(resolve(generatedPath)));

const installation = installationId("9007199254740993");
const other = installationId("9007199254740992");
const access = allowed => ({ $tag: allowed ? "allowed" : "blocked" });
const pauseValue = pause => ({ ...pause, resumeAt: BigInt(pause.resumeAt) });
const retryValue = retry => ({ slot: BigInt(retry.slot), phase: { $tag: retry.phase }, earliestAttempt: BigInt(retry.earliestAttempt) });
const limit = Number.MAX_SAFE_INTEGER;
const pause = { installationId: installation, resumeAt: unixSeconds(130) };
let cases = 0;

for (const id of [installation, other]) {
  for (const now of [100, 140, limit - 60, limit - 59, limit].map(unixSeconds)) {
    for (const retryAfter of [undefined, durationSeconds(0), durationSeconds(60), durationSeconds(200)]) {
      for (const resetAt of [undefined, unixSeconds(110), unixSeconds(400), unixSeconds(limit)]) {
        let expected;
        try {
          expected = { $tag: "pauseRecorded", pause: pauseValue(reporter.recordRateLimit(pause, id, now, { retryAfter, resetAt })) };
        } catch (error) {
          assert.ok(error instanceof RangeError);
          assert.equal(error.message, "Invalid Reporter unixSeconds");
          expected = { $tag: "pauseDeadlineOutsideRange" };
        }
        const delay = retryAfter === undefined ? { $tag: "noDelayHint" } : { $tag: "retryAfter", seconds: BigInt(retryAfter) };
        const reset = resetAt === undefined ? { $tag: "noResetHint" } : { $tag: "resetAt", time: BigInt(resetAt) };
        assert.deepEqual(generated.recordRateLimit(pauseValue(pause), id, BigInt(now), delay, reset), expected);
        cases++;
      }
    }
  }
}

for (const phase of ["ready", "waitingAfterFirstFailure", "waitingAfterSecondFailure", "deferred"]) {
  for (const slot of [4, 5, 6].map(hourlySlot)) {
    for (const now of [109, 110, 129, 130].map(unixSeconds)) {
      assert.deepEqual(generated.startPageRetry(BigInt(slot), BigInt(now)), retryValue(reporter.startPageRetry(slot, now)));
      cases++;
      for (const accessState of [undefined, ...["active", "suspended", "awaitingVerification"].map(phase => ({ installationId: installation, phase }))]) {
        for (const id of [installation, other]) {
          for (const paused of [undefined, pause]) {
            const retry = { slot: hourlySlot(5), phase, earliestAttempt: unixSeconds(110) };
            const knownPause = paused === undefined ? { $tag: "noPause" } : { $tag: "paused", pause: pauseValue(paused) };
            const actual = generated.mayRequestPage(retryValue(retry), knownPause,
              access(reporter.allowsSync(accessState, id)), id, BigInt(slot), BigInt(now));
            assert.deepEqual(actual, access(reporter.mayRequestPage(retry, paused, accessState, id, slot, now)));
            cases++;
          }
        }
      }
    }
  }
}

const phaseValue = phase => ({ $tag: phase === "ready" ? "accessReady" : phase === "renewing" ? "renewalPending" : phase });
for (const phase of ["ready", "renewing", "retryWithReplacement", "operatorAction"]) {
  assert.deepEqual(generated.allowsPageRead(phaseValue(phase)), access(reporter.allowsPageRead(phase)));
  cases++;
  for (const observation of ["tokenRejected", "replacementIssued", "renewalFailed", "permissionDenied", "readSucceeded"]) {
    assert.deepEqual(generated.advanceAccess(phaseValue(phase), { $tag: observation }),
      phaseValue(reporter.advanceAccess(phase, observation)));
    cases++;
  }
}

function monitorValue(monitor) {
  switch (monitor.kind) {
    case "quiet": return { $tag: "quiet", lastRun: monitor.lastRun === undefined
      ? { $tag: "noPreviousRun" } : { $tag: "ranAt", slot: BigInt(monitor.lastRun) } };
    case "blocked": return { $tag: "blockedOn", slot: BigInt(monitor.slot) };
    case "openIncident": return { $tag: "openIncident", openedAt: BigInt(monitor.openedAt), elapsedSlots: BigInt(monitor.elapsedSlots) };
  }
}

const monitors = [{ kind: "quiet" }, { kind: "quiet", lastRun: hourlySlot(5) }, { kind: "blocked", slot: hourlySlot(5) },
  { kind: "openIncident", openedAt: hourlySlot(5), elapsedSlots: 1 }];
for (const monitor of monitors) {
  for (const slot of [4, 5, 6, 7, 9, limit].map(hourlySlot)) {
    for (const outcome of ["githubBlockedPendingWork", "githubWorkRecovered", "noRecoveryEvidence"]) {
      const { monitor: next, alertSlot } = reporter.observeOutage(monitor, slot, outcome);
      const expected = alertSlot === undefined ? { $tag: "updatedMonitor", monitor: monitorValue(next) }
        : { $tag: "openedIncident", monitor: monitorValue(next), alertSlot: BigInt(alertSlot) };
      assert.deepEqual(generated.observeOutage(monitorValue(monitor), BigInt(slot), { $tag: outcome }), expected);
      cases++;
    }
  }
}

console.log(`Reporter and Buttermilk agree on ${cases} recovery and access cases.`);
