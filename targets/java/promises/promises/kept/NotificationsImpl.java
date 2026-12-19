// An implementation of promises.bm's Notifications that keeps its promises: the
// check runs the generated promise tests against it, and they must pass.
package agent;

import generated.*;

final class NotificationsImpl implements Notifications {
  private final java.util.Map<Path, Shown> shown = new java.util.HashMap<>();

  @Override
  public Shown current(Path path) {
    return shown.getOrDefault(path, new Shown.Nothing());
  }

  @Override
  public void syncFailed(Path path, Outcome outcome) {
    shown.put(path, new Shown.Showing(outcome));
  }

  @Override
  public void clear(Path path) {
    shown.remove(path);
  }
}
