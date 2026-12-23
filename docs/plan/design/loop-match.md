---
status: plan
summary: "Jump directly to a known state in a loop match while preserving bindings and cleanup."
date: 2026-11-13
phase: partial
built: [compiler/src/rust/names/gates.zig]
---
# Direct jumps for `#[loop_match]`

## Today

See `compiler/src/rust/names/gates.zig`.

The [feature gates](../../../compiler/src/rust/names/gates.zig) recognize
`#[loop_match]` and `#[const_continue]`. The dispatch optimization is pending.

## A constant transition

Check the loop shape, state type, update, patterns, guards and labeled breaks
against the pinned Rust edition. Diagnose an invalid transition at its attribute.

For `#[const_continue] break 'blk C`, resolve the first arm matching the constant.
Preserve the break's cleanup and the state update before jumping to that arm.
Run its pattern test and bindings on the new state. If the test fails, dispatch
from the head. This costs one test and makes a mistaken target recoverable.

Leave other transitions alone. Compare drops and borrow checking with rustc,
including a fieldless state with a destructor. Check that a range binding sees
the new state and that the successful edge skips the dispatch chain.
