// An implementation of promises.bm's Notifications that breaks a promise, keeping the first failure
// shown instead of replacing it: the promises' tests must report it as broken.txt says.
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
	if _, ok := n.shown[path]; !ok {
		n.shown[path] = generated.Shown_Showing{Outcome: outcome}
	}
}

func (n *NotificationsImpl) Clear(path generated.Path) {
	delete(n.shown, path)
}
