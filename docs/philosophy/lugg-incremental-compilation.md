---
status: record
summary: "Track what each declaration read, recompile only that, and patch the bytes in the binary."
date: 2026-12-23
---
<!--
url: https://mlugg.co.uk/posts/incremental-compilation-internals/
author: Matthew Lugg
year: 2026
principles: [2, 5]
stance: agree
-->
# Inside Zig's Incremental Compilation

Zig parses each file alone, then analyses small units: a type's layout, a declaration's type or
value, a function body. It records what each unit read, and stops when a recomputed value comes out
the same. Changed functions are written over the old ones in the output file. A change to a real
editor took 37 to 70 milliseconds. The author says the language was adjusted to make this easier.

Blaze keys a result by [what the work read](../plan/design/read-addressed.md), at the same grain,
and plans a dev loop with [no link
step](../plan.md#7-code-per-function-and-no-link-in-the-dev-loop).

Zig keeps this state in one running process for now, and saving it is future work. Blaze keeps its
records in a store, so a restart or another checkout can use them. In either design a read that went
unrecorded gives a wrong program, so a Blaze [simulation](../plan/design/read-addressed.md) redoes
cached work and compares the bytes.
