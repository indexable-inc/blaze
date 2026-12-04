---
status: current
summary: "Unified 2040 CPU+GPU+NPU (Apple Neural Engine) Rust-superset compute architecture for blaze: surface parser syntax (for [i: N], sum[k: K], q[h, i, d], with numeric), lexical numeric/monoid contracts & Blaze-2027 closed effects (blaze-ty, blaze-typeck, blaze-lir), Structured Compute IR with frontend, e-graph FlashAttention fusion, 3-way CPU/GPU/ANE placement, verified LIR + MSL 2.4 + WGSL + Apple MIL 1.3 codegen (blaze-cir), automated N-level hardware prober & schedule/swizzle synthesizer (blaze-hw-probe), layout-polymorphic AoS/SoA/AoSoA/Swizzled2D/AneNchw64 storage (blaze-layout-table), Aaltonen No-Graphics-API ABI + emitter + runnable 640x360 raytraced graphical POC (gpu), PGO-boosted compute lints + astlog rewrites, and codebase dogfooding."
date: 2026-12-03
---
# Unified 2040 CPU + GPU + NPU Compute Language, IR & Hardware ABI

## Overview

One Rust-superset language compiles pure, index-typed compute functions to hardware-floor code across **all three compute engines on modern silicon** — **CPU** (NEON / AVX-512 / SME), **GPU** (Metal MSL 2.4 / WGSL / Vulkan / NVIDIA / AMD), and **NPU / Apple Neural Engine** (CoreML MIL 1.3 over 64-byte aligned `IOSurface` unified memory) — with zero host/device struct seam and zero breakage to existing Rust crates (`superset-of-rust`).

## Implemented Architecture (3-Layer 2040 Stack)

### 1. Unified Surface Syntax, Edition 2027 & Type System
- **Parser (`crates/parser/src/parser.rs`, `crates/parser/src/grammar/expressions/atom.rs`, `crates/parser/src/input.rs`, `crates/parser/src/tests/compute.rs`)**:
  - 7-bit extension mask in parser token words.
  - Strictly opt-in syntax gated on `Extensions::{COMPUTE, NUMERIC, SCHEDULE, BLAZE_2027}`: pure parallel comprehensions `for [i: M, j: N] { ... }`, algebraic reductions `sum[k: K] (expr)` / `max` / `min` / `prod`, multi-index tensor access `q[h, i, d]`, and lexical numeric contracts `with numeric(acc = f32, reassociate, fast_exp = ulp(2)) { ... }` (plain Rust remains tree-identical).
- **Edition & File Outlines (`crates/edition/src/lib.rs`, `crates/blaze-file-items/src/lib.rs`)**:
  - `BlazeEdition::Blaze2027` (`closed_effects_by_default() == true`, `default_extensions() == Extensions::BLAZE_2027`), auto-detected in `detect_blaze_extensions` and keyed into `Outline::surface()`.
- **Type System, Contracts & LIR Bridge (`crates/blaze-ty/src/numeric_contract.rs`, `crates/blaze-ty/src/effect_ty.rs`, `crates/blaze-typeck/src/rules/compute_contracts.rs`, `crates/blaze-lir/src/numeric.rs`)**:
  - `NumericContract` (`AccumTy`, `MonoidKind`, `NumericFlags`, lattice `refines`/`meet`/`join`, `lir_fast_math_bits()`, ZST `NumericProof`) and effect-row device eligibility (`DeviceMode`, `DeviceProof`, `check_device_eligible`).
  - `ComputeContractChecker` in `blaze-typeck` enforcing `Blaze2027` closed-effects-by-default, `DeviceProof`, lexical `with numeric(...)` callee refinement, and `Uniformity`-checked convergent reductions.
  - `blaze_lir::numeric` lowering `NumericContractMask` → `blaze_lir::Flags`, `apply_numeric_contract`, `strip_fast_math_promises`, and `verify_float_contract`.

### 2. Structured Compute IR, Hardware Prober & Layout-Polymorphic Storage
- **`crates/blaze-cir`** (end-to-end `#![no_std]` sans-IO compiler sitting *above* flat LIR):
  - `frontend.rs`: parses & lowers compute surface syntax directly into `ComputeGraph` (`compile_end_to_end`).
  - `ir.rs` & `egraph.rs`: bounded e-graph algebraic fusion automatically deriving online-softmax `FusedFlashAttention` *only* when `NumericPolicy::allows_online_fusion()` holds (refusing under strict IEEE) and eliminating $O(N^2)$ intermediate HBM traffic.
  - `placement.rs`: 2-way (`choose_placement`) and 3-way energy/latency/throughput placement (`choose_placement_3way` across `Placement::{Cpu, Gpu, Npu}`, `NpuCostModel::APPLE_M4_ANE`).
  - `lower_lir.rs`: compiles `ComputeGraph` + `SynthesizedSchedule` into verified `blaze_lir::Func` (`verify_in` + `verify_float_contract`).
  - `lower_gpu.rs`: emits Aaltonen single-root-pointer MSL 2.4 (`threadgroup` XOR-swizzled tiles + online-softmax FlashAttention) and WGSL.
  - `lower_ane.rs`: static `check_npu_eligible -> NpuProof` (refusing dynamic `Worklist`), 64-byte aligned 4D `NCHW` `IOSurface` geometry (`iosurface_nchw64_for`), and direct Apple CoreML MIL 1.3 emission (`emit_cir_mil` using ANE’s `conv` 1×1 NCHW lowering for `MatMul` and `scaled_dot_product_attention` for `FusedFlashAttention`).
  - `eval.rs`: deterministic `#![no_std]` reference evaluator.
- **`crates/blaze-hw-probe`**: General N-level memory-hierarchy microbenchmark prober (`standard_probe_plan` + `calibrate_profile`, validated on synthetic NVIDIA/AMD/Apple traces and live Apple Silicon host CPU measurements) and constraint-driven schedule + 1-way bank-conflict-free XOR-swizzle synthesizer (`synthesize_schedule` → `SynthProof`).
- **`crates/blaze-layout-table`**: Layout-polymorphic `PolyTable<'a, L>` running one kernel identically across `Aos`, `Soa`, `AoSoA<W>`, `Swizzled2D<W, H>`, and Apple Neural Engine 64-byte aligned `AneNchw64` (`ane.rs`), plus lossless `convert_layout` and quantitative PGO `select_optimal_layout`.

### 3. Clean-Slate No-Graphics-API Hardware ABI & Runnable Graphical POC (`crates/gpu`)
- **`crates/gpu/src/abi.rs` & `crates/gpu/src/emit_abi.rs`**: Sebastian Aaltonen’s "No Graphics API" hardware ABI upgraded with Blaze safety — frame-bound 8-byte `RootPtr<'frame, T>`, `GpuFrameAlloc`, 32-bit bindless `TexId` `DescriptorHeap` (`TexDesc256`), compile-time inferred stage+hazard bitmask barriers (`HazardTracker` → `BarrierCmd`), pointer `TimelineSignal` split barriers, thin PSOs (`ThinRasterDesc`, `PipelineKey` invariant to winding/cull/blend/depth-stencil), bounded `UnifiedCmdBuf` (`Dispatch`, `DrawIndirect`, `KickMeshlets`, budget-checked `SpawnWave`), and zero-binding-table MSL 2.4 / WGSL emission (`emit_unified_msl`, `emit_unified_wgsl`).
- **`crates/gpu/src/{layout, schedule, worklist}.rs`**: CuTe-style 2D `Layout` + XOR swizzle + static `check_bank_conflicts -> ConflictFreeProof`, linear `AsyncCopyToken::wait()`, multi-vendor `TargetModel` + `verify_schedule`, `Monoid` tree reduction, bounded persistent wavefront `Worklist<T, CAP>`, and tiled online-softmax `flash_attention_f32` oracle.
- **Runnable Graphical POC (`crates/gpu/examples/poc_2040_renderer.rs`)**: `blaze run --manifest-path apps/Cargo.toml -p gpu --bin poc_2040_renderer -- <out.png>` exercises `GpuFrameAlloc`/`RootPtr`, `DescriptorHeap`/`TexId`, `HazardTracker`, thin `PipelineKey`, `ConflictFreeProof`, `verify_schedule`, `HostTlas`/`RayQuery`, persistent `Worklist` ray bounces, pure-Rust RGB24 PNG encoding (640×360), and `emit_unified_msl`/`emit_unified_wgsl`.
- **Live Apple Silicon Execution & Bare-Metal AGX Roadmap ([apple-silicon-metal-ane-agx.md](apple-silicon-metal-ane-agx.md))**: `crates/blaze-silicon` runs MSL 2.4 GPU kernels (`--metal` in `crates/gpu/examples/poc_2040_renderer.rs`, live `probe_live` hardware calibration) and CoreML MIL 1.3 on the Apple Neural Engine (`crates/gpu/examples/silicon_bench.rs`) over unified memory today, and defines the zero-throwaway Tier-2 path to direct Apple AGX GPU ISA and native ANE descriptors on bare-metal Blaze OS (skipping Apple AIR).

### 4. PGO-Boosted Compute Lints, Astlog Rules & Dogfooding
- **`crates/blaze-lint/src/rules` & `crates/blaze-lint-defs/src/lints.rs`**: 6 single-pass PGO-boosted compute rules (`sequential_float_accum`, `assert_instead_of_refinement`, `raw_thread_math`, `branch_divergent_inner_loop`, `dyn_dispatch_in_hot_loop`, `aos_hot_traversal`) + `tools/astlog/rules/compute-migration.astlog`.
- **Dogfooding**: Hot loops modernized across `crates/blaze-pbr` (`bloom.rs`, `denoise.rs`, `texture.rs`, `env.rs`) and `crates/blaze-cad-field` (`lower.rs`, `eval.rs`).
