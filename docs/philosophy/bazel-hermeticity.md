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

Blaze relies on this for [user code in a
build](../plan.md#8-user-code-is-sandboxed-and-its-reads-are-its-key). A script or macro runs in a
sandbox, and what it reads becomes part of its key.

Bazel asks people to declare the inputs of a step, and the step is the unit of work. Blaze [observes
the reads](../plan/design/read-addressed.md) and works on one function at a time. An undeclared read
is then a new fact in the key, not a leak to hunt for.
