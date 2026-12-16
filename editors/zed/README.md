# Buttermilk for Zed

Colors `.bm` files with Buttermilk's tree-sitter grammar. Zed builds the grammar
from its generated parser at the commit `extension.toml` pins, and reads the
highlighting queries from `languages/buttermilk/`, a copy of the grammar's.

Install it from Zed: **zed: install dev extension**, then choose this folder.
Zed fetches the pinned commit from GitHub over SSH, since the repository is
private, so the machine needs an SSH key with access to it.

`make editors` checks it: the copied queries must match the grammar's, and a
grammar changed since the pinned commit is reported as drift. To follow the
grammar, pin a newer commit on `main`.
