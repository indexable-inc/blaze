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

Blaze's [front end](../../../compiler/src/rust/README.md) parses outlines first and checks
a body only when needed. It still [records what each query read](../../../compiler/src/rust/reuse.zig).
Frozen Rust makes file boundaries a poor guide to dependencies. An impl can be in any file.
