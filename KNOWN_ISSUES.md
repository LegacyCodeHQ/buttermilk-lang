# Known issues

Problems we know about and have chosen to leave open for now. Each says what goes
wrong, why it is left, and the ways it could be fixed.

## Java leaves files for removed types

**Where:** `targets/java` ([Java](notebook/targets/java.md)).

`buttermilk-java` writes one file per type into a folder. When a type is removed
from the `.bm` file and the program is regenerated, its old file, such as
`Meters.java`, stays in the folder.

**Why it is left:** the folder also holds the files an agent writes, such as
`ConsoleImpl.java`, and the generator never touches those
([Contracts](notebook/reference/contracts.md)). From the folder alone it cannot
tell its own files from an agent's, so it deletes nothing.

**Possible fixes:**

- The generator writes into a folder of its own, and the agent's files go in
  another.
- The generator keeps a list of the files it wrote, and deletes only those.
