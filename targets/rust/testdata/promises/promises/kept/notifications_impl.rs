// An implementation of promises.bm's Notifications that keeps its promises: the
// check runs the generated promise tests against it, and they must pass.

use std::collections::HashMap;

pub struct NotificationsImpl {
    shown: HashMap<promises::Path, promises::Shown>,
}

/// The implementation `main` and the promises' tests use.
pub fn new_notifications_impl() -> NotificationsImpl {
    NotificationsImpl { shown: HashMap::new() }
}

impl promises::Notifications for NotificationsImpl {
    fn current(&mut self, path: promises::Path) -> promises::Shown {
        self.shown.get(&path).cloned().unwrap_or(promises::Shown::Nothing)
    }

    fn sync_failed(&mut self, path: promises::Path, outcome: promises::Outcome) {
        self.shown.insert(path, promises::Shown::Showing { outcome });
    }

    fn clear(&mut self, path: promises::Path) {
        self.shown.remove(&path);
    }
}
