---
status: record
summary: "Treat a compiler as a stream processor with constant scratch memory and an append-only output."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2025/12/23/static-allocation-compilers.html
author: Alex Kladov (matklad)
year: 2025
principles: [5]
stance: agree
-->
# Static Allocation For Compilers

A compiler cannot bound its input, but it can bound each chunk. Finished results go to an output
arena that only grows, and the work on one chunk uses a fixed amount of memory. Results then hold
indexes instead of pointers, so they are easy to write to disk. The author offers it as an idea to
try.

Blaze works this way: each worker has a frame that is reset after every item, and records are the
only thing that outlives a task ([parallel](../plan/design/parallel.md),
[memory](../plan/design/memory.md)).

Blaze does not fix the scratch size at startup, as TigerBeetle would. A frame may grow, and a
refused allocation fails that one job with a typed error
([bounds](../plan/design/bounds-have-parents.md)).
