---
status: record
summary: "Types that name the place they borrow from survive a move, where Rust's lifetimes do not."
date: 2026-12-23
---
<!--
url: https://smallcultfollowing.com/babysteps/blog/2026/02/27/dada-internal-references/
author: Niko Matsakis
year: 2026
principles: [2, 3]
stance: partly
-->
# How Dada enables internal references

In Dada, naming a variable makes a reference, giving a value away is written `.give`, and a
reference's type names the variable it came from. When the value moves, the type is updated to the
new name, so a struct can hold a string and pieces of it. This works because a reference is a
shallow copy and not a pointer. The author says the real implementation is behind the model.

It is the closest relative of what the
[philosophy](philosophy.md#2-rust-always-works-and-blaze-is-its-own-language) describes for a
Blaze edition: the signature says whether a function looks, changes or keeps.

Dada marks each change and each move at the call. Blaze's
[criteria](../../../compiler/design/edition.md#design-criteria) ask whether such a mark tells the reader
anything new. Blaze also needs its references to stay pointers, since Rust crates receive them.
