---
status: record
summary: "Agents know only languages with much public code, so a new language can no longer get started."
date: 2026-12-23
---
<!--
url: https://davegriffith.substack.com/p/the-last-programming-language-and
author: Dave Griffith
year: 2025
principles: [2, 9]
stance: disagree
-->
# The Last Programming Language, and the End of (A Bit Of) History

New languages used to grow because a few people accepted a hard start. Now a model writes Python
well and a new language badly, so those people lose too much and go back. No code is written, no
model learns it, and the language dies. The author expects Lean to survive, since its users already
value correctness over speed and it has a large library.

Blaze has part of an answer. Rust crates [work as they
are](../philosophy.md#2-rust-always-works-and-blaze-is-its-own-language), and the edition changes
Rust instead of starting over, so most of what a model knows still applies.

The rest is a bet that a strict compiler with [good evidence in its
errors](../plan/design/structured-output.md) teaches a model faster than a corpus does. Every change
that makes valid Rust an error spends some of that inherited knowledge. That cost should be
measured, not assumed.
