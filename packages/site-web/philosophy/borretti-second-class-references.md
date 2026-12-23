---
status: record
summary: "Without lifetimes you gain a trivial checker and lose iterators, views and safe links."
date: 2026-12-23
---
<!--
url: https://borretti.me/article/second-class-references
author: Fernando Borretti
year: 2023
principles: [2]
stance: partly
-->
# Second-Class References

If references exist only as arguments, a checker needs no lifetimes and little code. Most references
in Rust already work like this. The costs are real, though. Iterators store references, a function
cannot return a part of its argument, and data has to link by index, which can point at the wrong
table. The author decides to keep references in Austral.

This is the best short list of what a Blaze edition must still answer before it drops written
lifetimes. Typed ids cover the wrong table, and [contexts](../../../compiler/design/contextual-traits.md)
cover passing the table.

Iterators and returned views remain open. For now the edition keeps references that can be returned
and stored, and the [philosophy](philosophy.md#2-rust-always-works-and-blaze-is-its-own-language)
speaks only of dropping them from calls.
