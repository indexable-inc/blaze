---
status: record
summary: "A simple, incomplete system spreads first and improves later; the right thing arrives too late."
date: 2026-12-23
---
<!--
url: https://www.dreamsongs.com/RiseOfWorseIsBetter.html
author: Richard P. Gabriel
year: 1990
principles: [1]
stance: disagree
-->
# The Rise of Worse is Better

One school wants a design that is correct, consistent and complete. The other puts a simple
implementation first and gives up the rest when needed. Unix and C came from the second. They ran on
poor machines, spread everywhere, and were improved by the many people who already used them. The
last fifth of the right design takes most of the effort, and nobody waits for it.

Blaze begins where C and Rust already are. It [runs existing
Rust](../philosophy.md#2-rust-always-works-and-blaze-is-its-own-language), which is its answer to
how it could spread.

Blaze still picks the [design it would want in twenty
years](../philosophy.md#1-choose-the-design-you-would-want-in-twenty-years). It argues that agents
lower the cost of the last fifth. The article's warning stands: a system can be right and unused,
and a system with few users has few people to correct it.
