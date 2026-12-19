// An implementation of promises.bm's Notifications that breaks a promise, keeping the first failure shown instead of replacing it: the
// check runs the generated promise tests against it, and they must report it as broken.txt says.
import type { Notifications, Path, Shown, Outcome } from "../generated/index.ts";

export class NotificationsImpl implements Notifications {
  private readonly shown = new Map<string, Shown>();
  current(path: Path): Shown {
    return this.shown.get(path) ?? { $tag: "nothing" };
  }
  syncFailed(path: Path, outcome: Outcome): void {
    if (!this.shown.has(path)) this.shown.set(path, { $tag: "showing", outcome });
  }
  clear(path: Path): void {
    this.shown.delete(path);
  }
}
