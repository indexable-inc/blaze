---
name: memory-and-data
description: Load when choosing Rust storage, validating external data or writing shared records.
---

# Memory and data

## Rust allocation

Borrow input, stream into a caller's sink or use a fixed buffer before allocating.
Separate temporary scratch from retained results in the function signature.

- [`blaze_own::cap::Vec`](../../../crates/blaze-own/src/cap.rs) stores no allocator.
  Use the same allocator for growth and teardown. Keep it live through element destruction
  and every early return, including `?`.
- Use `BrandedAlloc::scope` with `BrandedVec` to enforce allocator identity across helpers.
  Check indices separately. A matching allocator says nothing about length.

## Rust input boundaries

Use [`bstd::safety`](../../../crates/blaze-std/src/safety.rs) where untrusted input enters.

- Validate extraction names with `RelPath::parse`. This checks spelling only.
  The driver must prevent traversal through symlinks.
- Validate site links with `Url::parse`. Escape the result for markup.
  Use `as_str` for transport because display formatting strips sensitive fields.
- Reject invalid alignments with `Align::new` and nonfinite numbers with `FiniteF32::new`.
- Bound nesting with `Depth<MAX>`. Before allocating from a wire count, call
  `WireSlice::checked_reserve_count` with the minimum encoded size of one element.
  Reject failure before growing the destination.

## Shared records

- Verify external bytes against their claimed identity before exposing a record.
  Bind the summary and bytes to the same verified handle. Reuse its digest for lookups.
- Use root-relative paths and item-relative spans. In Rust, keep `RelSpan` in the record
  and compute file offsets only when rendering diagnostics.
- Sort unordered entries and merge parallel results in input order.
  Exclude host names, timestamps, addresses and worker order from keys and outputs.
  Compare bytes from two different checkout roots when changing serialization.
- Publish a replacement only after its contents are complete.
  Model interruption points with [runtime effects](../runtime-code/SKILL.md).
