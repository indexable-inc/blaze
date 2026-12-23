---
status: record
summary: "Test features through data at the boundary, keep IO out of the core, and tests stay fast."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2021/05/31/how-to-test.html
author: Alex Kladov (matklad)
year: 2021
principles: [4, 6]
stance: agree
-->
# How to Test

A good suite would still be useful if the whole program were replaced by something that just gives
the right answers. So test what the program does, through one `check` function that takes data and
returns data. IO makes tests slow, not the amount of code, so the core should do none. Once cases
are data, they can be generated.

Protocols in Blaze are state machines that do no IO, and the same code runs in a test and in
production ([sans-IO](/packages/machine/sans-io-machines.md)). Tests run on a [simulated
machine](/packages/runtime/bstd-sim-test.md) with faults on by default.

The author treats a test as the main tool. For Blaze it is the last of four, after a type, a
contract and a model ([principle
6](philosophy.md#6-make-the-bug-impossible-then-prove-what-is-left)).
