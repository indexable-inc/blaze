---
status: plan
phase: partial
built: [compiler/src/rust/flow/teardown.zig]
summary: "Derive teardown for composite values and prevent a sans-IO value from retaining its provider."
date: 2026-11-27
---
# Context for composite teardown

## Today

See `compiler/src/rust/flow/teardown.zig`.

Extend [contextual cleanup](../../../compiler/src/rust/flow/teardown.zig) to the
[End trait](end-of-a-value.md). Derive the cleanup for tuples, structs and enums by
reflection. Visit fields in declaration order, and only the active variant's payload.
Copy a shared context for each field. Reborrow an exclusive context sequentially.
On failure or unwind, abandon every remaining field exactly once.

## Keep authority out of stored state

A sans-IO machine may retain an inert handle that constructs requests. Reject a field
that transitively owns or borrows a capability that executes them. Check the handle's
fields too, and report the full path to the capability. A vector with no stored
allocator still needs the check on its elements.

Give each provider a distinct lifetime brand. A handle can then name its device,
slab or allocator without storing a pointer to it. Pass the provider only to the
transitions that need it. Two unbranded providers of the same type require an
explicit choice at cleanup.
