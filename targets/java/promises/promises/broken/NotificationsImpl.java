// An implementation of promises.bm's Notifications that breaks a promise, keeping the first failure
// shown instead of replacing it: the promises' tests must report it as broken.txt says.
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
    shown.putIfAbsent(path, new Shown.Showing(outcome));
  }

  @Override
  public void clear(Path path) {
    shown.remove(path);
  }
}
