---
status: plan
summary: "Unified 2040 CPU+GPU Rust-superset compute architecture for blaze: lexical numeric/monoid contracts (blaze-ty, blaze-lir), effect-row device eligibility (DeviceProof), Structured Compute IR with e-graph FlashAttention fusion and CPU/GPU placement (blaze-cir), automated N-level hardware prober and schedule/swizzle synthesizer (blaze-hw-probe), layout-polymorphic AoS/SoA/AoSoA/Swizzled storage (blaze-layout-table), Aaltonen-style No-Graphics-API clean-slate GPU ABI (gpu::abi), CuTe-style tiles/worklists (gpu::{layout, schedule, worklist}), blaze-2027 edition & extension bits, PGO-boosted compute lints + astlog rewrites, and codebase dogfooding."
date: 2026-12-03
phase: partial
built: [crates/blaze-ty/src/numeric_contract.rs, crates/blaze-ty/src/effect_ty.rs, crates/blaze-lir/src/numeric.rs, crates/blaze-cir, crates/blaze-hw-probe, crates/blaze-layout-table, crates/gpu/src/abi.rs, crates/gpu/src/layout.rs, crates/gpu/src/schedule.rs, crates/gpu/src/worklist.rs, crates/edition/src/lib.rs, crates/blaze-file-items/src/lib.rs, crates/parser/src/input.rs, crates/blaze-lint/src/rules, crates/blaze-lint-defs/src/lints.rs, tools/astlog/rules/compute-migration.astlog]
unbuilt: [crates/blaze-lower/src/compute.rs, crates/blaze-emit/src/cir.rs]
---
# Unified 2040 CPU + GPU Compute Language, IR & Hardware ABI

## Today

- Built:
  - Type system & LIR bridge: `crates/blaze-ty/src/numeric_contract.rs` (`NumericContract`, `AccumTy`, `MonoidKind`, `NumericProof`), `crates/blaze-ty/src/effect_ty.rs` (`DeviceMode`, `DeviceProof`, `check_device_eligible`), and `crates/blaze-lir/src/numeric.rs` (`NumericContractMask`, `apply_numeric_contract`, `strip_fast_math_promises`, `verify_float_contract`).
  - Structured Compute IR, Hardware Prober & Layout-Polymorphic Storage: `crates/blaze-cir` (structured compute IR above LIR, bounded e-graph FlashAttention fusion gated on `NumericPolicy::allows_online_fusion()`, automatic CPU/GPU placement, `#![no_std]` evaluator), `crates/blaze-hw-probe` (N-level memory-hierarchy microbenchmark prober `standard_probe_plan`/`calibrate_profile` + constraint-driven schedule & XOR-swizzle synthesizer `synthesize_schedule`), and `crates/blaze-layout-table` (`PolyTable<'a, L>` over `Aos`/`Soa`/`AoSoA`/`Swizzled2D` + PGO `select_optimal_layout`).
  - Clean-slate GPU ABI & compute primitives: `crates/gpu/src/abi.rs` (Aaltonen No-Graphics-API ABI with frame-bound `RootPtr`, `GpuFrameAlloc`, 32-bit `TexId` `DescriptorHeap`, inferred stage+hazard bitmask barriers, `TimelineSignal`, thin PSO `PipelineKey`, bounded `UnifiedCmdBuf`), `crates/gpu/src/layout.rs` (CuTe `Layout`/swizzle/static `ConflictFreeProof` + linear `AsyncCopyToken`), `crates/gpu/src/schedule.rs` (multi-vendor `TargetModel` + `verify_schedule`), and `crates/gpu/src/worklist.rs` (`Monoid` tree reductions, bounded persistent `Worklist`, `flash_attention_f32` oracle).
  - Edition, extensions & lints: `crates/edition/src/lib.rs` (`BlazeEdition::Blaze2027`, `Extensions::{COMPUTE, NUMERIC, SCHEDULE, BLAZE_2027}`), `crates/blaze-file-items/src/lib.rs` (auto-detection & `Outline::surface()` keying), `crates/parser/src/input.rs` (7-bit extension mask), `crates/blaze-lint/src/rules` + `crates/blaze-lint-defs/src/lints.rs` (6 new PGO-boosted compute lints: `sequential_float_accum`, `assert_instead_of_refinement`, `raw_thread_math`, `branch_divergent_inner_loop`, `dyn_dispatch_in_hot_loop`, `aos_hot_traversal`), `tools/astlog/rules/compute-migration.astlog`, and dogfooding in `crates/blaze-pbr` and `crates/blaze-cad-field`.
- Not built:
  - Surface syntax lowering for `for [i: N]`, `sum[k: K]`, `with numeric(...)`, and `#[blaze::schedule(...)]` into `crates/blaze-lower/src/compute.rs` feeding `crates/blaze-cir`.
  - Direct Sota CPU SME/NEON and native GPU ISA emission from `crates/blaze-cir` + `crates/blaze-hw-probe` in `crates/blaze-emit/src/cir.rs`.

## Goal & Architecture

One Rust-superset language compiles pure, index-typed compute functions to hardware-floor code on **both** CPUs (NEON / AVX-512 / SME) and GPUs (NVIDIA, AMD, Apple Silicon, WebGPU), with zero host/device struct seam and zero breakage to existing Rust crates (`superset-of-rust`).

- **Chosen design (3-layer 2040 stack):**
  1. **Unified Language & Type System:** Effect-row device eligibility (`DeviceProof`), lexical `NumericContract` (`reassociate`, `acc`, `ulp`, `Monoid`), pattern/refinement types (`T is PAT`, `where const`), linear async tokens (`#[blaze::linear]`), `BlazeEdition::Blaze2027` (`closed_effects_by_default`, `Extensions::{COMPUTE, NUMERIC, SCHEDULE}`), and PGO-boosted migration lints + `astlog` rules.
  2. **Structured Compute Optimizer (`crates/blaze-cir`, `crates/blaze-hw-probe`, `crates/blaze-layout-table`, `crates/blaze-lir/src/numeric.rs`):** Preserves multi-dimensional tile geometry, index spaces, and monoid reductions above flat LIR for e-graph algebraic fusion, roofline CPU-vs-GPU placement, hardware-probed schedule/swizzle synthesis, and layout-polymorphic AoS/SoA/AoSoA/Swizzled storage.
  3. **Clean-Slate Hardware ABI (`crates/gpu/src/abi.rs`, `crates/gpu/src/layout.rs`, `crates/gpu/src/schedule.rs`, `crates/gpu/src/worklist.rs`):** Sebastian Aaltonen’s "No Graphics API" hardware ABI upgraded with frame-bound typed 64-bit `RootPtr<'frame, T>`, `GpuFrameAlloc`, 32-bit bindless `TexId` `DescriptorHeap`, compile-time inferred stage+hazard bitmask barriers, pointer `TimelineSignal` split barriers, thin PSOs invariant to dynamic state, and bounded unified-kernel commands (`Dispatch`, `DrawIndirect`, `KickMeshlets`, `SpawnWave`).
- **Losing alternative:** A separate GPU-only DSL (CUDA / WGSL / Triton) on top of monolithic PSOs, resource-list barriers, and flat scalar LIR — which duplicates structs, traps optimizers in scalar pointer soup, and causes PSO stutters.

## Cost Budget & Proof

- **Type/LIR/GPU overhead:** `NumericContract` is 3 bytes (`Copy`); `NumericProof`, `DeviceProof`, and `ConflictFreeProof` are ZST proof tokens (`verify-once`); `RootPtr<'frame, T>` is 8 bytes (`#[repr(transparent)]`); `TexId` is 4 bytes (`TexDesc256` = 32 bytes aligned).
- **Lint overhead:** Zero extra lex passes; every rule runs in bounded O(tokens) time over `View<'_>` with PGO heat boosting.
- **Verification:** 441 passing `blaze test` unit & equivalence tests across all 13 modified/created crates (`blaze-ty`, `blaze-lir`, `edition`, `blaze-file-items`, `parser`, `blaze-lint-defs`, `blaze-lint`, `blaze-cir`, `blaze-hw-probe`, `blaze-layout-table`, `gpu`, `blaze-pbr`, `blaze-cad-field`).
