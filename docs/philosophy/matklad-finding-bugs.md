---
status: record
summary: "Small random inputs compared with a second implementation find bugs that examples miss."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2026/09/19/finding-bugs.html
author: Alex Kladov (matklad)
year: 2026
principles: [6]
stance: agree
-->
# Finding Bugs

The author finds a known bug in the `regex` crate, and another one, by comparing it with
`regex-lite` on random input. The input should be small and tricky, not large, and the choice of
features should itself be random. If a reliable system has no second source of right answers,
building one is part of the work. A bug the fuzzer missed is first a bug in the fuzzer.

Blaze uses rustc as that second source for the Rust editions, and `crates/blaze-sim` has a
[comparison helper](../../crates/blaze-sim/src/differ.rs) for pairs of implementations. Vector code
is [tested against its scalar twin](../plan/design/std.md#simd).

The author is content with a plain random generator. Blaze records every choice on [one
tape](../plan/design/sim.md), so a failing case can be shrunk and replayed exactly.
