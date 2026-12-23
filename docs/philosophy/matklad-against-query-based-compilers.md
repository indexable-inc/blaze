---
status: record
summary: "Queries are a fallback; design the language so files and bodies can be compiled apart."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2026/02/25/against-query-based-compilers.html
author: Alex Kladov (matklad)
year: 2026
principles: [2, 5]
stance: partly
-->
# Against Query Based Compilers

A query engine can never do less work than the size of the change in its output, and it pays to
track dependencies that rarely matter. The author would rather design the language so that parsing,
name resolution and body checks split into independent pieces, and use plain passes over those
pieces.

Blaze parses and lowers each file alone into [ZIR](../plan/design/two-ir.md), and a body is checked
only when something needs it ([front end](../../compiler/src/rust/README.md)). The Blaze edition
refuses macros and plans to refuse glob imports, whose absence is what lets Zig handle each file
alone.

Blaze still records what each body read and finds results by it
([read-addressed](../plan/design/read-addressed.md)). Frozen Rust forces this: an impl can be in any
file. The Blaze edition could need less of it, and nobody has measured how much less.
