---
status: record
summary: "The rule against shared mutation is what lets you reason locally, with or without a collector."
date: 2026-12-23
---
<!--
url: https://without.boats/blog/references-are-like-jumps/
author: withoutboats
year: 2024
principles: [2, 3, 6]
stance: agree
-->
# References are like jumps

State that is both shared and mutable makes it impossible to understand one part of a program alone.
Lifetimes are usually explained as a way to avoid garbage collection, but their real use is
forbidding this. Copying a value when it is shared hides the conflict, where an error would tell the
author that the algorithm is confused.

That is the reason the Blaze edition keeps the borrow rule while it changes how borrowing is
written. [`&uniq`](../../../compiler/design/edition.md#selected-language-rules) names the promise, which is
uniqueness, and not mutation.

The article expects a language without first-class references to need effects or coroutines in their
place. Blaze plans [both](../../machine/sans-io-machines.md), and still keeps references that can
be stored, because existing Rust crates hand them over.
