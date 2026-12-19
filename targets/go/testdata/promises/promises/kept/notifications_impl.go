// An implementation of promises.bm's Notifications that keeps its promises: the
// check runs the generated promise tests against it, and they must pass.
package main

import "promises/generated"

type NotificationsImpl struct {
	shown map[generated.Path]generated.Shown
}

// newNotificationsImpl is the implementation main and the promises' tests use.
func newNotificationsImpl() generated.Notifications {
	return &NotificationsImpl{shown: map[generated.Path]generated.Shown{}}
}

func (n *NotificationsImpl) Current(path generated.Path) generated.Shown {
	if shown, ok := n.shown[path]; ok {
		return shown
	}
	return generated.Shown_Nothing{}
}

func (n *NotificationsImpl) SyncFailed(path generated.Path, outcome generated.Outcome) {
	n.shown[path] = generated.Shown_Showing{Outcome: outcome}
}

func (n *NotificationsImpl) Clear(path generated.Path) {
	delete(n.shown, path)
}
