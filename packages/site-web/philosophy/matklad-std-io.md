---
status: record
summary: "A standard library needs shared types, but files and sockets could be left to other libraries."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2024/08/12/std-io.html
author: Alex Kladov (matklad)
year: 2024
principles: [4]
stance: disagree
-->
# STD Doesn't Have to Abstract OS IO

What matters is whether a program needs exactly one of something. Types that appear in many
interfaces belong in the standard library. Wrapping the operating system does not have to: Rust
lived for years with random bytes in a separate crate. Files and sockets could be explored outside
too.

Blaze takes the author's test for shared types: one type for each idea, in one place. A `Dir` or a
`Clock` passes through nearly every interface, so by that test
[capabilities](/packages/runtime/std.md#capabilities) belong in the runtime.

Blaze goes the other way on IO. If each library brought its own way to reach the disk, a signature
could not show what a function touches, and one simulation could not run the whole program.
