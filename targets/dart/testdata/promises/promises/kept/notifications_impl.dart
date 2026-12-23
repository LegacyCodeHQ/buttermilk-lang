// An implementation of promises.bm's Notifications that keeps its promises: the
// check runs the generated promise tests against it, and they must pass.
import 'package:promises/promises.dart' as p;

final class NotificationsImpl implements p.Notifications {
  final Map<p.Path, p.Shown> shown = {};

  @override
  p.Shown current(p.Path path) => shown[path] ?? const p.Shown.nothing();

  @override
  void syncFailed(p.Path path, p.Outcome outcome) {
    shown[path] = p.Shown.showing(outcome: outcome);
  }

  @override
  void clear(p.Path path) {
    shown.remove(path);
  }
}
