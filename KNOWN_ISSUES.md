# Known issues

Problems we know about and have chosen to leave open for now. Each says what goes
wrong, why it is left, and the ways it could be fixed.

The [dated limitations assessment](docs/limitations.md) tracks current gaps.
It includes the confirmed difference in 32-bit integer addition at the overflow
boundary between TypeScript, Go, and Java.

Java leaving files for removed types was fixed by writing generated code into a
folder of its own. [Generated and agent code](notebook/targets/index.md#generated-and-agent-code)
