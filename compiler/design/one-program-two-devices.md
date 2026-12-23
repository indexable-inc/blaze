# One program, two devices

Choose a schedule for a whole region between observable uses. A host read between
two maps costs a wait. Two maps with no intervening read may fuse and pay once.

[Halide](https://people.csail.mit.edu/jrk/halide12/halide12.pdf) separates values
from traversal, storage and recomputation. Keep those choices in Blaze. From
[Futhark](https://futhark-lang.org/publications/ppopp19.pdf) take guarded versions
of regular nests. For 1,048,576 items, a million independent outputs and one
million-term dot product expose very different outer parallelism. Try outer rows
first, then split a long inner reduction only if its law permits. Neither paper
gives a CPU/Metal crossover for this Mac.

## What needs moving

Two patterns suffice for the regular work if map gets an index and bounded reads,
and reduce has an ordered fallback. Gather is an indexed read, stencil a fixed
neighborhood with a boundary rule. Keep both access patterns for costing.
A flag per input needs no compaction. Stable compaction would need prefix
positions (scan) and disjoint writes. No standalone scan or compaction here.

20 concrete compute entries in package applications and examples, counting each
entry once across backends. This is a source census, not evidence of dispatch.

| Source | Entries | Work |
|---|---|---|
| bfind-gpu | bm25_batch_score | map |
| bfind-gpu | cosine_similarity_64, trigram_bloom_filter | map of dot products or predicate folds, one score or flag per candidate |
| gpu/examples | genesis_world_pass, xdr_present_pass | map |
| gpu/examples | sample_buoyancy_pass, render_2040_scene | gather, including software ray traversal |
| gpu/examples | genesis_bloom_present_pass, sea_present_pass, svgf_denoise_pass, storm_cinema_present_pass, storm_capture_srgb_pass | stencil |
| gpu/examples | hull_wake_step, deck_swe_step | stencil and gather |
| gpu/examples | ocean_ifft_rows, ocean_ifft_cols | seven synchronized butterfly stages each |
| gpu/examples | rt_trace_restir_pass, sea_world_pass, storm_world_pass | map requiring hardware ray queries |
| harness-video | p010 | block stencil and shared atomic maximum |

14 fit directly. The two FFTs need phased maps with a visibility boundary,
the three ray queries need an equivalent traversal, and the atomic update
needs proof that only the final maximum matters. Keep such entries pinned
until those obligations are met.

[Graph templates](/packages/gpu-emit/src/gpu_compute.bl) add Input, Map,
Stencil2d and FusedMapStencil (maps), Reduce, FusedMapReduce, MatMul, Softmax
and FusedFlashAttention (nested maps and reductions), Fft2d (phases) and
Worklist (the Metal copy of the seed does not implement a dynamic queue).
Cooperative matrix instructions implement a schedule for matrix products.

Outside the 20, [silicon probes](/packages/silicon/src/probe_live.bl) prefixed
`bench_` cover maps (noop, triad, fp32_fma, sfu_exp2), dependent gathers
(sram_chase, dram_chase) and cooperative products (simdgroup_mma, na_fp16,
na_int8, na_fp32_rlx). The five [vocoder](/packages/tts/src/gpu_vocoder.bl)
entries conv1d, layer_norm, gelu, harmonic_osc and overlap_add_istft probe
bindings only. DSP still runs on CPU. Vertex and fragment pairs require
rasterization (slug_site, edge, node, glyph, image, line, panel, path,
sprite, surface, mascot, mascot_quad).

Test-only dispatches in [gpu](/packages/gpu/src/tests.bl), suffix `_cs`,
cover empty bodies (light, flat), maps (tuple_1d, tuple_3d, scale_ir,
barrier_ir), ray queries (rt_tex_ir) and exchange (fft128_sram_ir,
turbofish_shared_ir). [Silicon tests](/packages/silicon/src/tests.bl)
use maps (store_value, k, write_tex_pair, sum_tex_pair_to_u32, pass1_scale,
pass2_square_add, pass3_wave_bias, silicon_saxpy). Exclude synthetic compiler
IR fixtures and rejected programs.

[Native CPU](/compiler/src/ir/opt/autovec.zig) covers element maps, byte
search (minimum matching index with a sentinel), integer sum/min/max and
ordered recurrences. An arbitrary recurrence stays serial. The
[LIR vectorizer](/packages/lir/src/simplify/vectorize.bl) also describes
bitwise folds, floating sums and dots, including ordered lane extraction.

## Legality before cost

Use [NumericPolicy::STRICT](/packages/gpu-emit/src/gpu.bl) for equal bits.
Make this the default for automatic placement. It requests a contract, it
doesn't prove one. Copies of raw bits and integer operations with identical
width, overflow, shift and trap rules agree. For finite normal f32 inputs
and normal results, +, −, × and explicit fused multiply-add agree when
both round correctly to the same format and mode with the same operation
boundaries. Never silently fuse a multiply and add. Check subnormal flushing,
signed zero, NaN payloads and min/max ties separately. Require evidence for
division, sqrt, conversions and transcendental functions too. Preserve fold
order (summing 1e20, −1e20, 1 in f32 can give 1 or 0). If any reachable
case lacks evidence, keep the baseline. Relaxed exp error and regrouping
are separate permissions. A per-op error bound says nothing about final ULPs.

## What the language owes

1. **Biggest gap: prove independent iterations of an ordinary borrowed loop.**
   For example, `out[i] = shade(src[index[i]])` needs in-range reads,
   exclusive output slots, no hidden effects in user-defined `shade`, and
   loans lasting through completion even if a handle is forgotten. The same
   proof enables SIMD, worker partitioning and GPU launch.
2. Carry shape, layout, effects and possible failures through specialization.
   Guard unknown bounds or aliasing before launch. Preserve observable errors.
3. Carry proven merge laws, identity, order and numeric permissions. Require
   uniform barriers for shared tiles.

The local gpucore extraction keeps construction, verification, scheduling
proofs and optional reference evaluation in kernel-ir. The CPU simulator
and emitted shaders are useful oracles. Neither supplies this proof for a
user loop. Lower one checked body to both targets, keeping the CPU fallback.

## When and why

At build time discard illegal variants and estimate work and traffic. At first
use inspect the granted device, features, pipeline cache and profile. At each
call price actual shapes and residency with the existing
[placement model](/packages/gpu-emit/src/placement.bl), adding queue wait,
synchronization and any unpaid compilation to launch, transfer and
max(compute time, memory time). Charge only transfers crossing the region.
Prefer CPU on ties or missing evidence. An explicit device request still
reports an unsupported operation.

Proposed `why_here(call)` returns the recorded decision without rerunning it.
Include source span, rejected variants and failed proofs, shape, residency,
profile key, each cost term, winner and observed time if sampled. For example,
`{chosen: CPU, rejected: {Metal: "ordered f32 sum would regroup"}}`.
Sample completed calls without duplicating work. As in
[auto-perf](/packages/lir/auto-perf.md), merge samples into the next profile,
keyed by body, compiler, driver, device and contract. Freeze it for replay.
