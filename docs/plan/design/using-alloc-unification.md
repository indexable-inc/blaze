---
status: plan
summary: "Finish moving packages to containers that keep allocator identity without storing a handle."
date: 2026-12-02
phase: partial
built: [packages/own/src/cap.rs]
---
# One container per operation

## Today

[`packages/own/src/cap.rs`](../../../packages/own/src/cap.rs) supplies containers for
both heaps and arenas. Packages still use types that store the allocator.

## What must survive the move

- Keep scratch and returned storage in distinct regions. Require a unique provider
  at growth and teardown, including through trait methods, closures and nested fields.
  Reject use after a region ends. Equal lifetimes alone cannot prove allocator identity.
- Replace pointers retained across growth with checked indices or provide stable storage.
  Preserve maximum lengths and failure behavior. Hash and serialize the logical contents
  independently of capacity, address and counter width.
- Check every exit for leaks. Teardown of arena elements with no destructor should emit
  no instructions. Heap storage must be freed exactly once.
- Move callers together and remove each allocator-specific type after its last use.
  Reject new containers that store an allocator.
