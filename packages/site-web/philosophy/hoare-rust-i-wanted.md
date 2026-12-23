---
status: record
summary: "Rust's first designer would have traded speed and expressiveness for a much simpler language."
date: 2026-12-23
---
<!--
url: https://graydon2.dreamwidth.org/307291.html
author: Graydon Hoare
year: 2023
principles: [2, 3, 5]
stance: partly
-->
# The Rust I Wanted Had No Future

Rust's first designer lists what they would have done differently: references only as a way to pass
arguments, no written lifetimes, inference inside one statement, trapping integers, reflection, and
no inlining across crates. They would have paid for this with speed, and say few people would have
liked the result.

Several of these return in the Blaze edition's plan: a signature that says how a value is used,
[reflection](../../../compiler/design/comptime.md) in place of macros, and [arithmetic that must show it
fits](../../../compiler/design/explicit-overflow.md).

Blaze refuses the price. It keeps specialized code and library containers, and wants simplicity to
come from what can be left out and asked for. The author warns that this adds load on the reader, so
each removal needs a [command that prints
it](philosophy.md#3-write-for-a-reader-who-can-see-only-this-function).
