---
status: plan
summary: "Run inline ray queries on devices and check hit pipelines and acceleration structure lifetimes."
date: 2026-11-02
phase: partial
built: [packages/gpu/src/ray.rs]
---
# Device ray queries

## Today

Use `packages/gpu/src/ray.rs` as the CPU reference for [kernel](plan.md) queries.
Compare opaque triangle hits and misses first, then alpha tests, procedural
intersections and early termination. Test Vulkan and Metal before CUDA, where
candidate processing must split into OptiX programs.

## Acceleration structures with lifetimes

Borrow vertex and index buffers until a compacting build no longer reads them.
The top-level structure borrows each bottom-level structure it references.
Require exclusive access for refits, so a launch cannot race a rebuild.

## Typed pipelines

Check that every hit and miss shader accepts the payload type of its trace call.
Generate the shader binding table from each material record's type. Check the
recursion limit against the call graph and name the shader that exceeds it.

Map the pipeline to OptiX on CUDA and intersection function tables plus a compute
kernel on Metal. Measure the scheduling cost on scenes with many materials.
