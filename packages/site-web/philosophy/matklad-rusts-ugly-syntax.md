---
status: record
summary: "What looks like ugly Rust syntax is mostly Rust saying things that other languages hide."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2023/01/26/rusts-ugly-syntax.html
author: Alex Kladov (matklad)
year: 2023
principles: [2, 3]
stance: agree
-->
# Rust's Ugly Syntax

The author rewrites one noisy standard library function in the style of five other languages, and it
stays noisy. Then the author keeps Rust's syntax and removes meaning step by step: separate
compilation, control of memory layout, borrowing, and visible errors. Only then does it look clean.

This is why Blaze judges a feature by the mistakes it prevents and not by its length ([principle
3](philosophy.md#3-write-for-a-reader-who-can-see-only-this-function)). Shorter Blaze code has to
come from changed semantics, such as the [edition's](../../../compiler/design/edition.md#the-changes) handles
and error unions.

The author suggests the noise is the price of the meaning. Blaze thinks part of it can go without
losing anything, because the compiler can answer when asked what was left out.
