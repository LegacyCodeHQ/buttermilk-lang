# Sets

A set is a named collection of distinct values with no element order. A
`set<Item>` may be empty. A `set<Item>+` contains at least one item.
The initial implementation supports item types stored as `string`, `int`,
or `long`. A bracketed initializer in a set-typed position supplies its
members. A repeated literal member is an error.

A set can grant `==` for an emptiness check. An explicit conversion from
a possibly empty set to a compatible nonempty set uses the fact established
by the other branch of that check. A set has no `first` or ordered `for`
operation, and list append and list removal do not apply to it.

A set's identity is its membership. A representation that transports
members in a sequence gives the program no access to their positions.

## Inserting a member

A set's domain method can import `insertItem` from `std.sets` and call
it with its receiver and a runtime member. The receiver may be empty or
nonempty and has no declared upper bound. The item type grants `==`.

If the member is already present, only `alreadyPresent` runs, and the
receiver is unchanged. Otherwise only `inserted(updated)` runs.
`updated` has the receiver's declared type and contains its old members
plus the new member. Insertion has no order semantics.

```text
insertItem(drivers, driver) {
  alreadyPresent => alreadyEligible
  inserted(updated) => driverAdded(ids = updated)
}
```

## Removing a member

A nonempty set's domain method can import `removeItem` from `std.sets`.
The call names a possibly empty set of the same item type as its remainder
type. The item type grants `==`. The operation removes the requested
member if present. It runs the `noMatch` arm for an absent member and the
`matched(remaining)` arm otherwise. Empty-capable sets cannot receive
this operation.

```text
removeItem<EligibleDriverIds>(drivers, driver) {
  noMatch => driverNotEligible
  matched(remaining) => afterWithdrawal(remaining)
}
```
