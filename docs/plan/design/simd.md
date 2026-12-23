---
status: plan
phase: unstarted
summary: "Choose vector widths at compile time and dispatch a single checked function across CPU feature levels."
date: 2026-11-10
---
# Portable SIMD and multiversioning

Expose `core::simd` in the Blaze edition. Preserve Rust's feature gates in
frozen editions. Derive `native_lanes!(T)` from the unit's target features so
the layout is independent of the build host and of the selected clone.

Use 64 bytes for AVX-512F, 32 for AVX2 or LASX, 16 for a baseline vector set
such as SSE2 or NEON. Divide by element size with a minimum of one lane.
A clone needing a wider local vector can call a helper generic in the lane count.

## One check, several CPU levels

Check a `#[blaze::multiversion]` function once at baseline. Compile each instance
for the baseline and each requested feature set. Resolve implied features before
dropping levels that add nothing. Reject unknown, empty or duplicate levels and
more than eight. Default to x86-64 v2, v3 and v4 on x86-64. Keep the baseline
alone elsewhere unless the program requests levels.

Point the public symbol, function pointers and vtables at one dispatcher.
Initialize its cell to the baseline address so calls before startup are safe.
Detect features once per image and choose the last supported level. Reject
targets without detection. A direct call between clones requires the caller's
set to contain the callee's. No other path may expose a clone address.

Key each clone by its feature set and the dispatcher by the target, baseline
and ordered levels. Require identical result bits for every version. Reject
relaxed floating-point semantics. Test the generated sets and compare each
version against the baseline. Live patching still needs a rule for cell updates.

## Other targets

For differentiation, lift each lane to scalar operations, express reductions
as folds and restore vectors for matching expressions. For SPIR-V use vectors
of two to four elements, boolean masks, selects and shuffles. Refuse wider
vectors and CPU dispatch in device kernels.
