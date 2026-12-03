---
status: plan
summary: "Unified 2040 CPU+GPU Rust-superset compute architecture for blaze: lexical numeric/monoid contracts (blaze-ty, blaze-lir), effect-row device eligibility (DeviceProof), Structured Compute IR with e-graph FlashAttention fusion and CPU/GPU placement (blaze-cir), automated N-level hardware prober and schedule/swizzle synthesizer (blaze-hw-probe), layout-polymorphic AoS/SoA/AoSoA/Swizzled storage (blaze-layout-table), Aaltonen-style No-Graphics-API clean-slate GPU ABI (gpu::abi), CuTe-style tiles/worklists (gpu::{layout, schedule, worklist}), blaze-2027 edition & extension bits, PGO-boosted compute lints + astlog rewrites, and codebase dogfooding."
date: 2026-12-03
phase: partial
built: [crates/blaze-ty/src/numeric_contract.rs, crates/blaze-ty/src/effect_ty.rs, crates/blaze-lir/src/numeric.rs, crates/blaze-cir, crates/blaze-hw-probe, crates/blaze-layout-table, crates/gpu/src/abi.rs, crates/gpu/src/layout.rs, crates/gpu/src/schedule.rs, crates/gpu/src/worklist.rs, crates/edition/src/lib.rs, crates/blaze-file-items/src/lib.rs, crates/parser/src/input.rs, crates/blaze-lint/src/rules, crates/blaze-lint-defs/src/lints.rs, tools/astlog/rules/compute-migration.astlog]
unbuilt: [surface-syntax-lowering-for-compute-comprehensions, native-gpu-isa-codegen-from-blaze-cir]
---
# Unified 2040 CPU + GPU Compute Language, IR & Hardware ABI

## 1. Goal & Architecture

One Rust-superset language compiles pure, index-typed compute functions to hardware-floor code on **both** CPUs (NEON / AVX-512 / SME) and GPUs (NVIDIA, AMD, Apple Silicon, WebGPU), with zero host/device struct seam and zero breakage to existing Rust crates (`superset-of-rust`).

- **Chosen design (3-layer 2040 stack):**
  1. **Unified Language & Type System (`edition`, `blaze-ty`, `blaze-file-items`, `blaze-lint`):** Effect-row device eligibility (`DeviceProof`), lexical `NumericContract` (`reassociate`, `acc`, `ulp`, `Monoid`), pattern/refinement types (`T is PAT`, `where const`), linear async tokens (`#[blaze::linear]`), `BlazeEdition::Blaze2027` (`closed_effects_by_default`, `Extensions::{COMPUTE, NUMERIC, SCHEDULE}`), and PGO-boosted migration lints + `astlog` rules.
  2. **Structured Compute Optimizer (`blaze-cir`, `blaze-hw-probe`, `blaze-layout-table`, `blaze-lir::numeric`):**
     - `blaze-cir`: Structured Compute IR sitting **above** flat LIR so tile geometry, index spaces, and monoid reductions survive until e-graph algebraic fusion (auto-deriving online-softmax `FusedFlashAttention` *only* when `NumericPolicy::allows_online_fusion()` holds, refusing under strict IEEE) and roofline CPU-vs-GPU placement (`choose_placement`).
     - `blaze-hw-probe`: General N-level memory-hierarchy microbenchmark prober (`standard_probe_plan` + `calibrate_profile`) and constraint-driven schedule + conflict-free XOR-swizzle synthesizer (`synthesize_schedule` → `SynthProof`).
     - `blaze-layout-table`: Layout-polymorphic storage (`PolyTable<'a, L>`) executing one compute kernel identically across `Aos`, `Soa`, `AoSoA<W>`, and `Swizzled2D<W, H>`, plus quantitative PGO layout selection (`select_optimal_layout`).
  3. **Clean-Slate Hardware ABI (`gpu::abi`, `gpu::{layout, schedule, worklist}`):**
     - Sebastian Aaltonen’s "No Graphics API" hardware ABI upgraded with Blaze compile-time safety: frame-bound typed 64-bit `RootPtr<'frame, T>`, `GpuFrameAlloc`, 32-bit bindless `TexId` `DescriptorHeap`, compile-time inferred stage+hazard bitmask barriers (`HazardTracker` → `BarrierCmd`) and pointer `TimelineSignal` split barriers, thin PSOs (`ThinRasterDesc`, `PipelineKey` invariant to winding/cull/blend/depth-stencil), and bounded unified-kernel commands (`Dispatch`, `DrawIndirect`, `KickMeshlets`, `SpawnWave` with wave budget enforcement).
     - CuTe-style `Layout`/swizzle/static bank-conflict proof (`ConflictFreeProof`), linear `AsyncCopyToken`, bounded persistent wavefront `Worklist<T, CAP>`, and `flash_attention_f32` online-softmax reference oracle.
- **Losing alternative:** A separate GPU-only DSL (CUDA / WGSL / Triton) on top of monolithic PSOs, resource-list barriers, and flat scalar LIR — which duplicates structs, traps optimizers in scalar pointer soup, and causes PSO stutters.

## 2. Migration Lints & Codebase Dogfooding

Six new single-pass, PGO-boosted (`blaze-lint/src/pgo.rs`) token rules (`Rule` 79..=84, `Template` 1079..=1084, registered in `blaze-lint-defs` under `blaze::general`) plus `tools/astlog/rules/compute-migration.astlog`:
1. `blaze::sequential_float_accum` — sequential `let mut acc = 0.0; for ... { acc += ...; }` blocking SIMD/GPU tree reduction.
2. `blaze::assert_instead_of_refinement` — entry-guard `assert!(x < N)` / `assert!(d != 0)` better expressed as `T is PAT` / `where const`.
3. `blaze::raw_thread_math` — manual `global().x * stride + ...` or raw `workgroup_barrier()` in `#[gpu::kernel]` where `Chunks`/`Tiles`/`Layout`/`SharedWrite::barrier()` belong.
4. `blaze::branch_divergent_inner_loop` — unbounded `while`/`loop` in `#[gpu::kernel]`/`#[gpu::fragment]` where bounded `for` or `Worklist` compaction belongs.
5. `blaze::dyn_dispatch_in_hot_loop` — `&dyn`/`Box<dyn` in compute loops or shaders where `enum` + `VariantPatTy`, generics, or `for const` belong.
6. `blaze::aos_hot_traversal` — single-field slice iteration where `bstd::soa` / `PolyTable<Soa>` fixes CPU cache lines and GPU coalescing.

Dogfooded immediately across `crates/blaze-pbr` (`bloom.rs`, `denoise.rs`, `texture.rs`) and `crates/blaze-cad-field` (`lower.rs`).

## 3. Cost Budget & Proof

- **Type/LIR/GPU overhead:** `NumericContract` is 3 bytes (`Copy`); `NumericProof`, `DeviceProof`, `ConflictFreeProof` are ZST proof tokens (`verify-once`); `RootPtr<'frame, T>` is 8 bytes (`#[repr(transparent)]`); `TexId` is 4 bytes (`TexDesc256` = 32 bytes aligned).
- **Lint overhead:** Zero extra lex passes; every rule runs in bounded O(tokens) time over `View<'_>`.
- **Verification:** Unit + equivalence tests across `blaze-ty`, `blaze-lir`, `edition`, `blaze-file-items`, `blaze-lint`, `blaze-lint-defs`, `blaze-cir`, `blaze-hw-probe` (including live host CPU probe calibration), `blaze-layout-table`, `gpu`, `blaze-pbr`, and `blaze-cad-field`, plus release `blaze` hello-world smoke (`scripts/src/bin/smoke.rs`) before merge.

## 4. Follow-Up Waves

- **Built (this PR):** Full foundation across `blaze-ty`, `blaze-lir::numeric`, `edition` (`Blaze2027` + 6 extension bits) + `blaze-file-items` + `parser` 7-bit word mask, `blaze-lint` (6 new compute/GPU PGO lints) + `blaze-lint-defs` + `astlog`, `blaze-cir`, `blaze-hw-probe`, `blaze-layout-table`, `gpu::{abi, layout, schedule, worklist}`, and `blaze-pbr`/`blaze-cad-field` dogfooding.
- **Next wave:** Surface parser grammar + HIR/typeck/borrowck lowering for `for [i: N]`, `sum[k: K]`, `with numeric(...)`, and `#[blaze::schedule(...)]` feeding `blaze-cir` directly, plus Sota CPU SME/NEON and native GPU ISA codegen from `blaze-cir` + `blaze-hw-probe`.
