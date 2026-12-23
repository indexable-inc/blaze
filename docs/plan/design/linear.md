---
status: plan
summary: "How a closure or future should take responsibility for a linear capture."
date: 2026-11-02
phase: partial
built: [compiler/src/rust/flow/linear.zig]
---
# Who must finish a captured value?

## Today

See `compiler/src/rust/flow/linear.zig`.

The [flow check](../../../compiler/src/rust/flow/linear.zig) refuses captures that would
leave a closure owing a value. The [remaining limits](../../../compiler/src/rust/extensions.md#limits-of-linearity-and-teardown)
also cover async functions.

## Passing on the obligation

Borrowing a value leaves its owner responsible. Moving one into a closure should make
the closure itself linear. Dropping it uncalled would lose the value. An `FnOnce`
body starts with the capture live and has to hand it on or finish it on each successful exit.
Reject a by-value capture that needs to move out of a shared or mutable receiver.

The same rule should apply to an async block. Dropping an unpolled future must
account for its captures. Check cancellation at each suspension separately.

Generic code must opt in to taking such a closure. A combinator that may skip the call
could otherwise discard the capture. A bound like `T: Linear` would get this backwards.
The opt-in **relaxes** the usual permission to drop a parameter. A trusted
`#[blaze::consumes]` boundary takes responsibility for what it accepts.
