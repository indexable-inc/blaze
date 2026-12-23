---
status: plan
summary: "Reuse cached work across compiler edits that leave its producer unchanged."
date: 2026-11-16
phase: partial
built: [compiler/src/store/artifact_cache.zig, packages/ids/src/producer.rs]
---
# Identify the code that made a result

## Today

See `compiler/src/store/artifact_cache.zig` and `packages/ids/src/producer.rs`.

A [compiler identity](../../../compiler/src/store/artifact_cache.zig) covers unrelated
changes too. A hand-written version risks missing the one change that matters.

## Per-function identity

Keep the request key independent of the producer. Otherwise changing the expander
would also rename every reference to a macro call, including diagnostic locations.
Require the [producer identity](../../../packages/ids/src/producer.rs) when forming
the result key used for storage and lookup.

Derive that identity from the entry function, its transitive callees and the build
settings that affect them. Keep the whole compiler identity whenever those dependencies
are incomplete. Change one producer in isolation and check that only its results
and their dependents need recomputing.
