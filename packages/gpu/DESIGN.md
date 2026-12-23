# Compile a kernel with its host

## Today

Connect the kernel types in `packages/gpu/src/lib.bl` and the verifier in
`packages/gpu-emit/src/verify.bl` to the native compiler.

Collect device code from each kernel entry instantiated by the host. Share types
and generic arguments across the boundary. One descriptor carries the entry name,
parameter layout and binary for each target. The application chooses a driver.
Reject unsupported operations at their source rather than silently switching devices.

## Memory safety by construction

A launch scope must borrow each output exclusively and each input for reading
until the device finishes. A guard alone cannot enforce this because safe code
can forget it. Extend disjoint output slots to workgroup tiles. Check the grid,
partition and buffer length together before launch.

Require the workgroup to finish writing before any thread receives a shared
read view. Diagnose divergent barriers at the controlling branch. For CPU
execution split the body at barriers, run each phase across all threads, and
carry live values in per-thread arrays. Map subgroup operations to SIMD lanes.

Compare a tiled integer matrix product on CPU and Metal. Instantiate one
generic kernel at two types on CUDA. Check that a device fault reaches the host
with its entry name and source location.

Use the same collector for [shaders](/packages/gpu-emit/shaders.md), [ray tracing](raytracing.md)
and [differentiation](/packages/algebra/autodiff.md).
