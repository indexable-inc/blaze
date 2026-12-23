---
status: plan
summary: "Give native build scripts and macros the same grant checks and cache inputs."
date: 2026-11-20
phase: unwired
built: [packages/comptime]
---
# Compile-time grants

## Today

See `packages/comptime`.

Route every native macro and build script request through the same
[host protocol](../../../packages/comptime/src/lib.rs). A separate file or
environment adapter could omit a failed lookup from the cache key.

Compare expansions, output files and read lists across the sandbox routes.
Keep the host architecture in the key until cross-host equality is
established. Include the module, export, inputs, checked reads, environment
answers and command results. A probe for an ungranted variable must record
its absence so granting it later invalidates the answer.

Exhausted fuel or an interrupted run leaves no record. A wall deadline can
stop work but cannot determine a verdict.
