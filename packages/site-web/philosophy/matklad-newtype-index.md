---
status: record
summary: "Use 32-bit indexes instead of pointers by default, and give each table its own index type."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2025/12/23/zig-newtype-index-pattern.html
author: Alex Kladov (matklad)
year: 2025
principles: [3, 5]
stance: agree
-->
# Newtype Index Pattern In Zig

Indexes take half the memory of pointers, make cycles easy to express, and let whole arrays be
copied to disk or a socket. The saving is spread evenly, so a profiler will not show it, and the
author uses indexes before measuring. The risk is using an index with the wrong array, which a
distinct type prevents.

Blaze lists `usize` for every index as one of the things [Rust's std got
wrong](/packages/runtime/std.md#what-rusts-std-got-wrong-and-what-the-runtime-does), and builds typed 32-bit
ids and columns (`packages/typed-table`, [`packages/own`](/packages/own/src/soa.bl)).

Zig lets anyone turn an integer into any index. Blaze also wants a checked index to carry its proof,
so that later uses need no bounds check.
