---
status: record
summary: "Passing values in and back out gives memory safety with no borrow checker at all."
date: 2026-12-23
---
<!--
url: https://verdagon.dev/blog/linear-types-borrowing
author: Evan Ovadia
year: 2023
principles: [2, 6]
stance: partly
-->
# What Vale Taught Me About Linear Types, Borrowing, and Memory Safety

If a function takes a value and returns it, nothing is shared, and the compiler can drop every
safety check. The author concludes that safety in Rust comes from ownership, and that `&mut` is a
convenience over it. The price is that observers, back references and other shared designs do not
fit, so Vale adds a run-time generation check for those.

Blaze uses the same two tools. Values that must be handed on are [linear](../../compiler/src/rust/flow/linear.zig),
and long-lived links are [handles with a generation](../../packages/mem/src/handle.rs).

Vale puts the run-time check under ordinary references. In Blaze it belongs to a type the author
chose, so that a [signature](../philosophy.md#3-write-for-a-reader-who-can-see-only-this-function)
shows where a lookup can fail.
