// An implementation of promises.bm's Notifications that keeps its promises: the
// check runs the generated promise tests against it, and they must pass.

use std::collections::HashMap;

pub struct NotificationsImpl {
    shown: HashMap<generated::Path, generated::Shown>,
}

/// The implementation `main` and the promises' tests use.
pub fn new_notifications_impl() -> NotificationsImpl {
    NotificationsImpl { shown: HashMap::new() }
}

impl generated::Notifications for NotificationsImpl {
    fn current(&mut self, path: generated::Path) -> generated::Shown {
        self.shown.get(&path).cloned().unwrap_or(generated::Shown::Nothing)
    }

    fn sync_failed(&mut self, path: generated::Path, outcome: generated::Outcome) {
        self.shown.insert(path, generated::Shown::Showing { outcome });
    }

    fn clear(&mut self, path: generated::Path) {
        self.shown.remove(&path);
    }
}
