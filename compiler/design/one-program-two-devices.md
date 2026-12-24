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

[Native CPU](/compiler/src/ir/opt/loop_lanes.zig) covers element maps and
integer sums, and [searches](/compiler/src/ir/opt/loop_search.zig) for the
first byte that ends a loop. An arbitrary recurrence stays serial. The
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

## Trial on the M5 Max

**No stable size cutoff.** The faster median switched 6, 6 and 5 times
respectively. Even the largest input split the vote. At 256 MiB scale took
36.6–396.9 ms on CPU and 47.4–94.4 ms on GPU. These overlapping observations
cannot establish a precise crossing or a reliable winner.

This measures three [Map operations](/packages/gpu-emit/src/gpu.bl) through
macOS Core Image, **not Blaze-generated code**. One CIColorKernel source per
operation ran via a software context and a Metal device context. For each
RGBAf pixel (0.25, 0.5, 0.75, 1), return vec4(E, 1) with E equal to
`s.rgb * 0.5`, `s.rgb * s.rgb` or `exp(s.rgb)`. The control returns s.rgb.
First and last pixels matched within 0.005 on every render. This checks gross
errors only. No device trace or bitwise conformance test.

🔅 Median µs, CPU/GPU, 18 CPU and 40 GPU cores available, framework chooses
occupancy. Five serial pairs per square input, CPU first then reverse the
order each pair. Load averages 108/144/160 at start and 112/143/159 at end.
Time from applying the kernel through synchronous host bitmap completion,
including binding overhead, staging and wait. Input construction and allocation
excluded, intermediate caching disabled. Control estimates the whole handoff
plus a trivial map. It cannot isolate dispatch. Keep the first sample at each
new size, including any page faults.

| Input | Scale | Square | Exp | Control |
|---:|---:|---:|---:|---:|
| 1 KiB | 611/709 | 1033/885 | 1453/1691 | 816/678 |
| 4 KiB | 677/650 | 1261/452 | 1036/970 | 987/841 |
| 16 KiB | 1049/1770 | 524/544 | 3002/9744 | 804/560 |
| 64 KiB | 1110/1187 | 1136/855 | 2344/2712 | 498/422 |
| 256 KiB | 1562/1126 | 1106/1229 | 1779/2492 | 1087/491 |
| 1 MiB | 13623/1250 | 1429/1296 | 2021/11030 | 549/576 |
| 4 MiB | 1866/2500 | 3319/2870 | 7784/2214 | 1742/1197 |
| 16 MiB | 26726/6024 | 7676/5290 | 3522/21495 | 6007/3427 |
| 64 MiB | 46228/13421 | 11338/22175 | 30654/21838 | 22128/24636 |
| 256 MiB | 42906/66092 | 82648/79937 | 70825/40404 | 37669/46015 |

🧊 On the same cores, median source construction via `kernelWithString`
over five fresh entry names cost 497.9, 485.4 and 475.5 ms respectively.
Additional first 1 KiB renders cost 20.0/14.9, 17.6/14.7 and 15.6/14.5 ms
(CPU/GPU, alternating first device). Contexts already existed. Driver caches
were uncontrolled and lazy compilation is inseparable from first use.
Do not bake these framework costs into Blaze. Measure its emitted variants
and resident chains before enabling automatic placement.
