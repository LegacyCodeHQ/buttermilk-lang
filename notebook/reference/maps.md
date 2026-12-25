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
