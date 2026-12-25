# Maps

A named `map<Key, Value>` holds at most one value for each key. A map can
be empty. Keys use a named type stored as `string`, `int`, or `long`.
A map initializer is a bracketed sequence of `(key = ..., value = ...)`
entries. Its keys are distinct scalar literals. The written order creates
no ordering for the map's entries.

A domain method can import `getItem` from `std.maps` and call it with
its receiver and a key. The key type grants `==`. Exactly one arm runs.
`noMatch` is selected for an absent key, including every lookup on an
empty map. `matched(value)` binds the stored value at the map's value
type. Each arm produces the surrounding domain result.

```text
getItem(downloads, edition) {
  noMatch => noLocalCopy
  matched(copy) => localCopyStatus(copy)
}
```

## Adding an item

A map's domain method can import `addItem` from `std.maps` and call it
with its receiver, a key, and a value. The key and value are evaluated
once, in that order, and fit the map's declared key and value types.
The key type grants `==`.

If the key already exists, only `alreadyPresent` runs. The stored
value stays associated with that key. Otherwise only `inserted(updated)`
runs. `updated` has the receiver's map type and contains its previous
entries plus the new entry.

```text
addItem(downloads, edition, (job = job, phase = fetching)) {
  alreadyPresent => downloadAlreadyTracked
  inserted(updated) => downloadQueued(downloads = updated)
}
```
