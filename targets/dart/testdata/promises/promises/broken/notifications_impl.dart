// An implementation of promises.bm's Notifications that breaks a promise, keeping
// the first failure shown instead of replacing it: the promises' tests must report
// it as broken.txt says.
import 'package:promises/promises.dart' as p;

final class NotificationsImpl implements p.Notifications {
  final Map<p.Path, p.Shown> shown = {};

  @override
  p.Shown current(p.Path path) => shown[path] ?? const p.Shown.nothing();

  @override
  void syncFailed(p.Path path, p.Outcome outcome) {
    shown.putIfAbsent(path, () => p.Shown.showing(outcome: outcome));
  }

  @override
  void clear(p.Path path) {
    shown.remove(path);
  }
}
