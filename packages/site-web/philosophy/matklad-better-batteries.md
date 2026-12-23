---
status: record
summary: "The size of a standard library matters less than who has the capacity to keep it good."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2026/08/20/better-batteries.html
author: Alex Kladov (matklad)
year: 2026
principles: [4]
stance: partly
-->
# Better Batteries

Whether a standard library should be small or large is the wrong question. Python's is large and
uneven, Go's is large and good, and Rust's began very well but its team now has little capacity for
new design. The useful question is which organization produces good interfaces over many years.

Blaze's answer is [a set of packages](/packages/runtime/std.md), written by the team that owns the compiler and
changed together with all of its users.

The author sees design capacity as the scarce thing, and agents do not obviously supply it. They
make it cheap to rewrite every caller after a bad choice, which is a different thing from choosing
well. A large standard library could still become uneven.
