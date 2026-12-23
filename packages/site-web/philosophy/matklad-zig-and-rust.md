---
status: record
summary: "Rust lets strangers' code fit together safely; Zig lets one team control everything."
date: 2026-12-23
---
<!--
url: https://matklad.github.io/2023/03/26/zig-and-rust.html
author: Alex Kladov (matklad)
year: 2023
principles: [1, 3, 8]
stance: partly
-->
# Zig And Rust

The author compares rust-analyzer, which expects bugs and contains them, with TigerBeetle, which
allocates at startup, puts a limit on everything, owns all of its IO and tests by simulation. Rust's
strength is a contract between parts that a machine checks. Zig's is a small language for people who
hold the whole program in their heads.

Blaze takes TigerBeetle's habits: IO and time are passed in, and an allocator is given to each
[method that grows](/packages/runtime/std.md#memory-is-explicit) and to no other.

Blaze does not accept the trade. An agent never holds the whole program in its head, so it needs the
checked contracts most of all, and it needs them inside a project one team owns.
