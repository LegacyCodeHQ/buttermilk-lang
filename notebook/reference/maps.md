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

## Replacing an existing value

A map's domain method can import `replaceItem` from `std.maps` and
call it with its receiver, a key, and a replacement value. The call
returns the receiver's map type with that value stored under the key
and every other entry preserved.

A successful `getItem` establishes that the key exists in its
`matched(value)` arm. The evidence applies to the same receiver and
key inside that arm, including nested branches. Names, immutable
paths, and scalar literals can identify the key. Bind a computed key
once and use the binding in both calls. Evidence about a shadowed
binding ends where that binding is hidden.

The domain method can inspect the stored value before choosing to
replace it. For example, a download completion can check the job ID
and phase before storing a ready copy.

## Removing an existing item

A map's domain method can import `removeItem` from `std.maps` and
call it with its receiver and a key. A successful `getItem` must have
established that entry in the current `matched(value)` arm. The same
receiver, key, and scope rules as `replaceItem` apply. The checker
reports F5 when that evidence is missing.

The call returns the receiver's map type with the selected key gone
and every other entry preserved. Removing the last entry returns an
empty map. The domain method handles an absent key in the lookup's
`noMatch` arm.
