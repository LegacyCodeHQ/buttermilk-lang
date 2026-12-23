// An implementation of promises.bm's Notifications that breaks a promise, keeping
// the first failure shown instead of replacing it: the promises' tests must report
// it as broken.txt says.
import Promises

public final class NotificationsImpl: Promises.Notifications {
    private var shown: [Promises.Path: Promises.Shown] = [:]

    public init() {}

    public func current(path: Promises.Path) -> Promises.Shown {
        shown[path] ?? .nothing
    }

    public func syncFailed(path: Promises.Path, outcome: Promises.Outcome) {
        if shown[path] == nil { shown[path] = .showing(outcome: outcome) }
    }

    public func clear(path: Promises.Path) {
        shown[path] = nil
    }
}
