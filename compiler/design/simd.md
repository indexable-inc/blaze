# Portable SIMD and multiversioning

## What works today

[Portable instruction meanings](/packages/cpu/src/portable.bl) take arrays by value.
The [NEON tests](/packages/cpu/src/lib.bl) compare table lookup, sign bits and
saturating add three ways, using arrays, safe SIMD and the original instructions.
The scalar definitions are executable references. The compiler does not yet
derive instruction patterns from them.

[ByteKernel](/packages/sys/src/cpu.bl) takes its width from the caller's CPU
facts. For example, a counter can implement `run<const N: usize>` by iterating
over `self.input.as_chunks::<N>()` and handling the remainder once. Call
`features.run_bytes(counter)` outside the loop. Each size must give the same
answer. Constructible feature bits can choose a block size safely. They cannot
prove that running a target-specific instruction is safe.

The AArch64 selector recognizes adjacent full-word additions followed by
unsigned wrap tests. The low sum starts the carry. Each middle word adds the
two inputs, tests for wrap, adds the incoming bit, tests again and joins
the flags with OR. The allocation checker bounds one group to three such
middle words. An intervening memory access ends the group.

To inventory the remaining feature gates and detection macros, run
`rg -o --no-filename '\b(target_feature|is_\w+_feature_detected!)' packages -g '*.bl' | sort | uniq -c`.
This counts occurrences in comments, strings and tests too. Review each
before removing it. Feature detection supplies OS register state, target
attributes authorize instruction use, and tests use detection to avoid
running unsupported implementations.

## Proposed compiler support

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
