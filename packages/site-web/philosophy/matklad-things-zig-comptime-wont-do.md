---
status: record
summary: "Compile-time code is easier to trust when it cannot do IO, emit source or add methods."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2025/04/19/things-zig-comptime-wont-do.html
author: Alex Kladov (matklad)
year: 2025
principles: [3, 8]
stance: agree
-->
# Things Zig comptime Won't Do

Zig's compile-time code cannot see the host machine, build source text, accept custom syntax, add
methods to a type, or do any IO. It can only specialize ordinary code on known values, and that
covers most uses. The limits make it repeatable, safe to cache and possible to reason about.

The Blaze edition drops macros for the same mechanism: `inline for` over a type's fields and
functions that return types ([comptime](../../../compiler/design/comptime.md),
[edition](../../../compiler/design/edition.md#safe-by-default)). Files, the environment and the clock are
refused there too.

The author names Zig's cost: generic code is checked only when it is used. Blaze keeps Rust's
checking at the declaration, with a bound that says what holds for every field.
