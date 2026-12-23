---
status: record
summary: "A type that cannot be dropped turns \"please clean this up\" into a compile error."
date: 2026-12-23
---
<!--
url: https://smallcultfollowing.com/babysteps/blog/2023/03/16/must-move-types/
author: Niko Matsakis
year: 2023
principles: [3, 6]
stance: agree
-->
# Must move types

Rust stops you from doing something bad, but nothing makes you do something good. A destructor
cannot take arguments, cannot wait, and can be skipped. A value that has to be moved before the
function returns fixes this. The hard parts are `?`, panics, and generic code that assumes
everything can be dropped.

Blaze has this as [`#[blaze::linear]`](../../../compiler/src/rust/flow/linear.zig), and bstd uses it for tasks, reads
in flight and files with unsynced writes
([std](../../runtime/std.md#values-that-must-be-finished)).

The author worries about growing Rust's type system and proposes opting out of `Drop` in every
generic bound. Blaze also has to decide how [closures and futures](../../../compiler/src/rust/flow/linear.md)
take responsibility for the values they capture.
