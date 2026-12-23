---
status: plan
summary: "Limit stack promotion across recursion, allocator changes and inlining."
date: 2026-11-02
phase: partial
built: [packages/lir/src/simplify/escape.rs]
---
# Stack promotion

## Today

See `packages/lir/src/simplify/escape.rs`.

The [LIR promotion pass](../../../packages/lir/src/simplify/escape.rs)
handles local escape. The remaining question is when a whole program
can afford the frame and omit allocator calls.

Keep counts visible to programs with a custom allocator even where
Rust permits allocation elision. Prove the allocator is the system
allocator before promotion. Key code on that choice and leave shared
library bodies alone when the final allocator is unknown.

Budget the final frame after inlining. Reject possible recursion,
including indirect callbacks, until the call graph rules it out. Cap
each value at 512 bytes with alignment at most 16 and all promoted
values together at 2 KiB in constructor block order.

Preserve drop order on every exit, including unwind. Before promoting
a growing buffer, prove a fixed capacity covers every push. Keep element
destructors when removing the free. Removing an atomic reference count
also needs proof that no other thread can observe its synchronization.
