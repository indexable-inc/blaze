---
status: plan
summary: "Warn when a header already implies a written bound and its removal preserves resolution."
date: 2026-11-13
phase: partial
built: [compiler/src/rust/items/bounds.zig, compiler/src/rust/items/generics.zig]
---
# Redundant bounds

## Today

See `compiler/src/rust/items/bounds.zig` and `compiler/src/rust/items/generics.zig`.

[Header bounds](../../../compiler/src/rust/items/bounds.zig) and
[anonymous parameters](../../../compiler/src/rust/items/generics.zig)
await [verification](../../../compiler/src/rust/tests/solve.zig).

The proposed `blaze::implied_bound_written` lint should offer to remove a
bound only when the header as written supplies it. An alias can hide a
type that implies the bound. A shorthand such as `A::Out` can itself
need the bound before the header can be lowered. Recheck the edit and
keep the bound if resolution would change or become cyclic.
