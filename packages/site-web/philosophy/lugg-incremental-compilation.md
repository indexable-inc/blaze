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

Blaze also [tracks reads](../../../compiler/src/rust/reuse.zig) and stops when a recomputed
fact is unchanged. A missing read can leave a wrong answer in the cache, so the
[reuse tests](../../../compiler/src/rust/tests/reuse.zig) compare an incremental check with a fresh one.
