import assert from "node:assert/strict";
import { resolve, sep } from "node:path";
import { pathToFileURL } from "node:url";

const [reporterRoot, generated] = process.argv.slice(2);
if (!reporterRoot || !generated) {
  console.error("usage: node compare-reporter-calendar-windows.mjs <reporter-app-root> <generated-calendar_activity.ts>");
  process.exit(2);
}

const root = pathToFileURL(resolve(reporterRoot) + sep);
const {
  activityDateWindow: reporterDateWindow,
  countedActivityWindow: reporterCountedWindow,
  parseActivityMonth,
} = await import(new URL("src/domain/calendar-activity.ts", root));
const { unixSeconds } = await import(new URL("src/domain/time.ts", root));
const { activityDateWindow, countedActivityWindow } = await import(pathToFileURL(resolve(generated)));

const secondsPerDay = 86_400;
const projectWindow = ({ startDay, endDay }) => ({ startDay: BigInt(startDay), endDay: BigInt(endDay) });
const projectTime = seconds => ({ value: BigInt(seconds) });

const months = ["1969-12", "1970-01", "2027-02", "2027-12", "2028-01", "2028-02", "2028-03", "2032-02"];
const periods = [
  { kind: "rolling" },
  ...months.map(month => {
    const period = parseActivityMonth(month);
    assert.ok(period, month);
    return period;
  }),
];
const leapMidnight = Date.parse("2028-02-29") / 1000;
const times = [0, secondsPerDay - 1, secondsPerDay, leapMidnight - 1, leapMidnight, Number.MAX_SAFE_INTEGER];
let selected = 0;
let counted = 0;

for (const now of times.map(unixSeconds)) {
  for (const period of periods) {
    const label = period.kind === "rolling" ? "rolling" : `month starting ${period.window.startDay}`;
    const expected = reporterDateWindow(now, period);
    const input = period.kind === "rolling"
      ? { $tag: "rolling" }
      : { $tag: "month", window: projectWindow(period.window) };
    const window = activityDateWindow(projectTime(now), input);
    assert.deepEqual(window, projectWindow(expected), `${label}, now ${now}`);
    selected++;

    const { startDay, endDay } = expected;
    const start = startDay * secondsPerDay;
    const end = endDay * secondsPerDay;
    const middle = Math.floor((startDay + endDay) / 2) * secondsPerDay;
    const samples = new Set([0, now, start - 1, start, middle, end, end + secondsPerDay]);
    for (const cutoff of samples) {
      if (cutoff < 0 || !Number.isSafeInteger(cutoff)) continue;
      assert.deepEqual(
        countedActivityWindow(window, projectTime(cutoff)),
        projectWindow(reporterCountedWindow(expected, unixSeconds(cutoff))),
        `${label}, now ${now}, cutoff ${cutoff}`,
      );
      assert.deepEqual(window, projectWindow(expected), "capping preserves the display window");
      counted++;
    }
  }
}
console.log(`Reporter and Buttermilk agree on ${selected} display windows and ${counted} counted windows.`);
