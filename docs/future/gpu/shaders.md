---
status: plan
summary: "Compile typed shader entries directly and compare rendered frames with the existing emitter."
date: 2026-11-06
phase: partial
built: [packages/gpu-macros/src/ir.rs, packages/gpu-emit/src/lib.rs]
---
# Build shaders from checked functions

## Today

Replace syntax lowering in `packages/gpu-macros/src/ir.rs` with a device build
from checked bodies. Reuse `packages/gpu-emit/src/lib.rs` for target emission.
Start with a device artifact dependency, then collect generic entries with the
[host program](plan.md). Include target, emitter version and options in the key.
A build script that invokes another compiler hides those inputs.

## Lowering

Read the stage, interpolation, resources and binding slots from each constant
entry descriptor. Check the host layout against the device layout field by
field. Report the first mismatch, including padding such as Metal's 16-byte
stride for an array of three-component float vectors.

Keep address spaces and structured control flow through lowering. Nest loops
and branches using the dominator tree. Reject irreducible edges by function
and location. A dispatch loop could turn a uniform derivative or implicit
texture sample into a divergent operation. Compare the blocks visited before
and after restructuring under identical branch choices.

Diagnose unsupported recursion, allocation and unwinding at the reachable
call. Decide how the host learns which invocation failed a bounds check.

## Verifying the switch

Switch one entry at a time. Compare host bindings, entry names, transfer curves
and offscreen frames of Harness and its mascot. Fix the pose with Reduce Motion
as well as a fixed clock. Keep both PNGs and the unclipped float frames.
Start with a maximum absolute difference of 1/1024 of white and report each
pixel over the limit with its position.
