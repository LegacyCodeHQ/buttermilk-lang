// An implementation of promises.bm's Notifications that keeps its promises: the
// check runs the generated promise tests against it, and they must pass.
import Promises

public final class NotificationsImpl: Promises.Notifications {
    private var shown: [Promises.Path: Promises.Shown] = [:]

    public init() {}

    public func current(path: Promises.Path) -> Promises.Shown {
        shown[path] ?? .nothing
    }

    public func syncFailed(path: Promises.Path, outcome: Promises.Outcome) {
        shown[path] = .showing(outcome: outcome)
    }

    public func clear(path: Promises.Path) {
        shown[path] = nil
    }
}
