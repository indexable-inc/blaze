---
status: plan
phase: partial
built: [compiler/src/rust/items/lower.zig]
summary: "Prove pattern refinements, struct invariants and relations between lengths at every use."
date: 2026-11-13
---
# Refined values

## Today

See `compiler/src/rust/items/lower.zig`.

[Range patterns](../../../compiler/src/rust/items/lower.zig) can express a bound.
Prove a claimed bound everywhere it can break. When proof fails, show the needed
relation, the known range and where it came from. A runtime check cannot discharge
that obligation.

## One value

- Keep the base layout of `i32 is 0..=100`. Widen subsets freely, propagate ranges
  through checked arithmetic and use excluded values as niches. Prefer a narrow
  integer when its entire domain fits. Doubling a `u30` fits in `i32`.
- Narrow enum variants through `match` and `let else`. Allow direct field access
  once a single variant remains. Reject writes through a unique reference that
  would break its refinement.
- Canonicalize finite constant sets by sorting and deduplicating. Use subset
  inclusion for widening and report missing members in an incomplete match.

## Relations

A module-level struct may declare `#[blaze::invariant(self.len <= self.cap)]`
only with private fields. Prove it at construction. Permit field mutation only
through a mutable struct parameter and restore the invariant before passing it
on or returning. Treat raw pointer writes as unproved.

A caller proves `requires`, then assumes `ensures` over entry values and the result.
A function assumes its requirements and proves every return. Use library contracts
for measures such as length. For instance, appending a slice increases length by
the slice length. This lets both a caller and a callee reason about indexing
without teaching the compiler a container name.

## Bounded proof

Accept boolean combinations of linear inequalities over locals, fields and measures
with constant coefficients. Reject unsupported clauses at their declarations.
At joins retain only common facts. Widen at loop heads and keep preserved bounds.
Track mutations by epoch, preserving unrelated fields and facts that a call's
effects cannot change. Test this with a pair of vectors whose lengths must agree
on return even when the two pushes happen separately.

Search for implications to depth four with fuel 256 per query. Report exhaustion
as incomplete. Key each verdict by the body and clauses it read. Remove overflow
and bounds checks only after validating that the proof applies to the lowered code.
