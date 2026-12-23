---
status: record
summary: "A better Rust compiler would drop object files, work in parallel within a crate, and be hermetic."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2023/01/25/next-rust-compiler.html
author: Alex Kladov (matklad)
year: 2023
principles: [1, 5, 8]
stance: agree
-->
# Next Rust Compiler

Compiling to object files and then linking wastes work, since generic code is compiled many times
and thrown away. The author asks for one program that compiles and links, parallel work inside a
crate, access to resolved code for tools, no hidden inputs, and a lazy front end that survives
errors. The compiler itself should be an ordinary library.

Blaze shares the goals of [work per item](../../../compiler/src/rust/README.md) and
[confined macros](../../../compiler/src/project/scripts.zig).

The author wants a stable interface for tools. Blaze promises none, and moves its own tools whenever
the compiler changes. Tools written by others get data, not a library.
