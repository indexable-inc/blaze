---
status: record
summary: "A library can offer files without ambient authority, but only for code that opts in."
date: 2026-12-23
---
<!--
url: https://github.com/bytecodealliance/cap-std
author: the cap-std contributors
year: 2020
principles: [4, 8]
stance: partly
-->
# cap-std

A `Dir` stands for an open directory, and files are opened only beneath it, even when a path
contains `..` or a link that leads out. On new Linux kernels one system call does the whole check.
The project says plainly that this is no sandbox: any code can still call `std::fs` or use `unsafe`.

The runtime has the same [`Dir`](/packages/runtime/std.md#capabilities) with the same system call, and adds
the permission to its type, as in `Dir<ReadOnly>`.

What cap-std cannot do is take the old door away. Blaze owns the compiler, so it can [refuse ambient
calls](/compiler/design/edition.md#what-the-edition-removes) in new code and run old build scripts in
a sandbox. For an ordinary Rust dependency that door is still open today.
