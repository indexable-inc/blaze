---
status: record
summary: "Only resources need move semantics; plain data should copy itself without a mark."
date: 2026-12-23
---
<!--
url: https://without.boats/blog/revisiting-a-smaller-rust/
author: withoutboats
year: 2020
principles: [2, 3]
stance: partly
-->
# Revisiting a 'smaller Rust'

The author splits types into resources, which have identity and changing state, and data, which is
only information. Rust treats nearly everything on the heap as a resource because it cares who frees
it. A language for applications could let strings and maps copy freely and keep moves for files and
sockets.

The edition's [handles](../../../compiler/design/edition.md#selected-language-rules) take one part of this. A
type whose clone is a second reference to the same thing copies itself, and the last use is a move.

A string or a vector is never a handle in Blaze. Copying one allocates, and that cost must stay in
the code. Without a garbage collector there is no way to make it free, and the article names cheap
copying of large data as the open research problem.
