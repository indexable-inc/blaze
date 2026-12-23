# Portable SIMD

Expose `core::simd` in the Blaze edition. Preserve Rust's feature gates in
frozen editions. Derive `native_lanes!(T)` from the unit's target features so
the layout is independent of the build host.

Use 64 bytes for AVX-512F, 32 for AVX2 or LASX, 16 for a baseline vector set
such as SSE2 or NEON. Divide by element size with a minimum of one lane.

For differentiation, lift each lane to scalar operations, express reductions
as folds and restore vectors for matching expressions. For SPIR-V use vectors
of two to four elements, boolean masks, selects and shuffles. Refuse wider
vectors in device kernels.
