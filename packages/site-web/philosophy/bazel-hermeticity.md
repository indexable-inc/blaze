---
status: record
summary: "If a build sees only declared inputs, its results can be cached, shared and repeated."
date: 2026-12-23
---
<!--
url: https://bazel.build/basics/hermeticity
author: the Bazel authors
year: 2026
principles: [5, 8]
stance: partly
-->
# Hermeticity

A hermetic build gives the same output for the same source, whatever is installed on the machine. It
treats tools as inputs with a hash and isolates each step. This buys caching, parallel work and
builds that can be repeated. The page lists the usual leaks: timestamps, system compilers, and steps
that write into the source tree.

Blaze [confines build scripts and macros](../../../compiler/src/project/scripts.zig).
Inside the compiler the unit of work can be smaller than a build step. Blaze
[records what a query read](../../../compiler/src/rust/reuse.zig) so an edit need only
invalidate answers that depend on it.
