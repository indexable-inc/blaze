---
status: record
summary: "Laziness makes an IDE fast; incrementality is what you add when the language prevents laziness."
date: 2026-12-23
---
<!--
url: https://rust-analyzer.github.io/blog/2020/07/20/three-architectures-for-responsive-ide.html
author: Alex Kladov (matklad)
year: 2020
principles: [5]
stance: agree
-->
# Three Architectures for a Responsive IDE

The author compares a per-file index, compiler snapshots after headers, and a query engine. The
first two are fast because they skip most of the code, with almost no incremental machinery. Rust
needs the third because macros and crate-wide name resolution leave nothing smaller than a crate to
skip.

Blaze takes the skipping first: outlines are parsed for every crate and a body only when something
needs it ([front end](../../../compiler/src/rust/README.md)).

The [reuse check](../../../compiler/src/rust/reuse.zig) tracks what each query read. If a body edit
leaves its signature unchanged, callers that read only the signature can keep their answers.
