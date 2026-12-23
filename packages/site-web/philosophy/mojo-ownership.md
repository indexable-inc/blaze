---
status: record
summary: "Mojo puts ownership in argument conventions, reads by default, and ends values at last use."
date: 2026-12-23
---
<!--
url: https://mojolang.org/docs/manual/values/
author: Modular
year: 2026
principles: [2]
stance: partly
-->
# Introduction to ownership

An argument is an immutable reference unless the function says `mut`, which changes it, or `var`,
which takes it. The caller writes nothing for a read or a change and `^` to give a value away.
Values die after their last use. Lifetimes exist as "origins" and appear only when a function
returns a reference or a type holds one.

This shows a shipped language where the signature decides and the call stays plain, as the
[philosophy](philosophy.md#2-rust-always-works-and-blaze-is-its-own-language) describes. Blaze
also plans [early drop](../../../compiler/src/rust/flow/early-drop.md), but only for values that merely free memory.

Mojo destroys guards after the last use too. Blaze keeps those to the end of the scope, because Rust
readers and Rust crates expect a lock to be held there. Mojo's strings copy when written to, a
hidden cost that Blaze would show.
