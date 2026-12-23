---
status: record
summary: "Pass IO in as a value, and separate \"may run in any order\" from \"must run at once\"."
date: 2026-12-23
---
<!--
url: https://kristoff.it/blog/zig-new-async-io/
author: Loris Cro
year: 2025
principles: [4, 8]
stance: partly
-->
# Zig's New Async I/O

A Zig function that does IO will receive an `Io` value, as it already receives an allocator. The
program picks threads or an event loop once, and one library serves both. The article also separates
two ideas: calls whose order does not matter, and calls that deadlock unless they overlap.

The runtime took that distinction. A task says [`may_overlap` or
`must_overlap`](/packages/runtime/std.md#tasks-and-waiting), and one worker is enough for the first
kind.

Zig hands over one `Io` with everything in it. Blaze splits it into [files, network, clock and
more](/packages/runtime/std.md#capabilities), so a signature says which one is used. In the article,
asking for overlap that cannot be had is a panic, and the author must remember to finish each
future. In the runtime the first is a typed error, and a task ends with its scope.
