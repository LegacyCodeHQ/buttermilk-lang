// An implementation of promises.bm's Notifications that keeps its promises: the
// check runs the generated promise tests against it, and they must pass.
import type { Notifications, Path, Shown, Outcome } from "../generated/index.ts";

export class NotificationsImpl implements Notifications {
  private readonly shown = new Map<string, Shown>();
  current(path: Path): Shown {
    return this.shown.get(path) ?? { $tag: "nothing" };
  }
  syncFailed(path: Path, outcome: Outcome): void {
    this.shown.set(path, { $tag: "showing", outcome });
  }
  clear(path: Path): void {
    this.shown.delete(path);
  }
}
