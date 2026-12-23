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
needs it ([front end](../../compiler/src/rust/README.md)).

Blaze goes further than an IDE needs, because the same results also serve builds and restarts. It
keeps them on disk, keyed by [what the work read](../plan/design/read-addressed.md), instead of in
the memory of one server.
