---
status: record
summary: "Go, Rust, Swift and Zig agree on marked calls and a separate panic path, but not on error types."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2025/12/29/second-error-model-convergence.html
author: Alex Kladov (matklad)
year: 2025
principles: [3, 7]
stance: partly
-->
# The Second Great Error Model Convergence

Newer languages mark each call that can fail, treat bugs as something other than errors, and return
errors as values. What an error value should hold is still open. A full enum is exact but spreads
through the program and collects dead variants, and one universal error type is easy but unchecked.

Blaze picks exact sets that are written or inferred per function, and `?` widens a small set into a
larger one ([error sets](../../../compiler/design/error-sets.md)). That aims at the middle the author calls
poorly served.

The author counts invisible panics as part of the agreement. Blaze disagrees there: `panic` is one
of the [effects](../../../compiler/design/effects.md) a signature can be asked for.
