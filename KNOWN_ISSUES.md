# Known issues

Problems we know about and have chosen to leave open for now. Each says what goes
wrong, why it is left, and the ways it could be fixed.

The [dated limitations assessment](docs/limitations.md) tracks current gaps.
The [integer overflow rule](notebook/primitives/integers.md#overflow) records
the resolved decision for `int` addition outside the signed 32-bit range.

Java leaving files for removed types was fixed by writing generated code into a
folder of its own. [Generated and agent code](notebook/targets/index.md#generated-and-agent-code)
