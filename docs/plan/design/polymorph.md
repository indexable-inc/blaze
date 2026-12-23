---
status: plan
summary: "Share generic instances before generating code by tracking how the body observes each argument."
date: 2026-11-02
phase: partial
built: [compiler/src/ir/opt/poly_dedup.zig]
---
# Share generic code before lowering

## Today

See `compiler/src/ir/opt/poly_dedup.zig`.

[Identical body folding](../../../compiler/src/ir/opt/poly_dedup.zig) compares lowered bodies.
To avoid making them twice, decide which instances share a body before lowering.

## What can the body tell apart?

Propagate uses over direct calls, drops and recursive cycles to a fixed point.
Give each argument the least specific key that preserves all observations.

- Ignore an unused argument. For a type seen only through thin pointers, keep the pointer shape.
- For a sized value without drop observed only by layout, keep size, alignment, ABI class,
  sign extension, niches and inhabitance.
- Keep the concrete type for reflection, dispatch, unsizing, assembly and unknown uses.

Keep concrete representatives so later passes never have to handle free parameters.
Name the shared instance from the canonical key, independent of discovery order.
Limit sharing to internal functions whose addresses may coincide.

For cold code, consider passing a hidden table of methods, vtables and drop functions
through one thunk per instance. Measure the size saved against the cost of indirect calls.
