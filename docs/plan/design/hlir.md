---
status: current
summary: "Unified RVSDG-based High-Level IR (`crates/blaze-hlir`) between `blaze-body` and `blaze-lir`: structured `If`/`For`/`While`/`Switch` regions, functional `Map`/`Filter`/`Reduce`/`Scan`/`Zip`/`Tile`/`SoaField` combinator fusion, uniformity & GPU safety verification (`verify_safe_gpu_hlir`), `blaze-body-lower::hlir` + `blaze-cir` unification, direct MSL/WGSL/SPIR-V 1.6/PTX 8.4-8.7/LIR lowering without Relooper, live `gpu::abi` -> `blaze-silicon` Metal 3.2 execution, and completed deletion of `crates/blaze-gpu-emit/src/structurize.rs`."
date: 2026-12-06
phase: built
built: [crates/blaze-hlir, crates/blaze-cir/src/hlir_bridge.rs, crates/blaze-body-lower, crates/blaze-gpu-emit, crates/blaze-tts/src/gpu_vocoder.rs, crates/blaze-silicon/src/abi.rs, crates/blaze-silicon/src/abi_driver.rs, crates/gpu/src/abi.rs]
---
# Unified Structured `blaze-hlir` (RVSDG)

## Today

Slices 1/3, 2/3, and 3/3 of `crates/blaze-hlir` are built, verified, and wired end-to-end across compiler front-end lowering, GPU backends, live Apple Silicon Metal 3.2 execution, and `blaze-tts`:

- **RVSDG Core (`crates/blaze-hlir/src/ir.rs`):** `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero-stored-allocator Struct-of-Arrays tables (`UnmanagedSoa` + `UnmanagedVec` + `UnmanagedString`) representing nested `If`/`Switch`/`For`/`While` regions, functional combinators (`Source`, `Map`, `Filter`, `Zip`, `Reduce`, `Scan`, `Tile`, `SoaField`, `FusedPipeline`), explicit `HlirTy::State` effect tokens, `Uniformity` lattice, `GpuBuiltinKind`, and `NumericPolicy`.
- **Single-Pass Verifier & GPU Safety Proofs (`crates/blaze-hlir/src/verify.rs`):** iterative RVSDG verifier checking region-tree integrity, lexical scoping, types, linear state-token discipline, and convergent GPU barriers (`NonUniformBarrier`), minting a BLAKE3-digested Rule-74 `VerifiedHlir` proof token; plus `verify_safe_gpu_hlir` enforcing portable `Pod` scalar types, workgroup-shared SRAM budgets, and static vs. fuel-bounded loop policies to mint `VerifiedSafeGpuHlir` + `HlirGpuSafetyCert`.
- **Tree-Level Combinator Fusion (`crates/blaze-hlir/src/fuse.rs`):** collapses `Map ∘ Filter ∘ Map ∘ Reduce`/`Scan`/`Zip` chains into a single zero-allocation `FusedPipeline` loop with dead-node elimination and `FusionStats { fused_stages, loops_eliminated, pipelines_created, dead_nodes_eliminated }`.
- **Slice 2/3 — Front-End Lowering (`crates/blaze-body-lower`, `crates/blaze-cir/src/hlir_bridge.rs`):** lowers typed `blaze-body` GPU kernels (`blaze-body-lower::hlir`) and `blaze-cir` `ComputeGraph`s (`CirGraphSource`) directly into `blaze-hlir` -> fusion -> verified `blaze-lir` + structured GPU backends.
- **Slice 3/3 — Direct Zero-Relooper Backends (`crates/blaze-hlir/src/{lower_lir,lower_gpu,lower_spirv,lower_ptx}.rs`):** lowers verified RVSDG directly to verified CPU `blaze-lir::Func` and directly to structured **MSL** (BindSlots & Aaltonen `RootPointer` ABI), **WGSL**, **SPIR-V 1.6** (+ built-in structural & dominance `validate_spirv`), and **NVIDIA PTX 8.4 / 8.7** (`sm_80` .. `sm_100a`, `NumericPolicy`-aware FMA contraction) with zero Relooper and zero `goto`/state-machine loops.
- **Live Metal 3.2 Execution (`crates/gpu/src/abi.rs`, `crates/blaze-silicon/src/{abi,abi_driver}.rs`):** Aaltonen single-root-pointer `gpu::abi::UnifiedCmdBuf` (`RootPtr`, `GpuFrameAlloc`, `HazardTracker`, `BarrierCmd`, `TimelineSignal`) executes HLIR-emitted MSL directly on Apple Silicon Metal hardware via `blaze-silicon::abi_driver`.
- **`blaze-tts` Migration & Relooper Deletion (`crates/blaze-tts/src/gpu_vocoder.rs`, `crates/blaze-gpu-emit`):** all 5 `blaze-tts` vocoder kernels (`Conv1D`, `LayerNorm`, `Gelu`, `HarmonicOscillatorBank`, `OverlapAddIstft`) compile and verify directly through `blaze-hlir` (`verify_module` + `verify_safe_gpu_hlir` -> `bstd::gpu::SafeKernelRef`, direct WGSL + MSL emission). `crates/blaze-gpu-emit/src/structurize.rs` and all legacy flat-CFG LIR-Relooper emitters/passes are deleted; `crates/blaze-gpu-emit` now delegates all GPU emission and safety proofs to `blaze-hlir` while keeping its hot-reload delta producer (`hot_gpu.rs`).

## Representation: Regionalized Value State Dependence Graph (RVSDG)

Every `HlirFunc` owns a tree of `RegionId`s stored in three alignment-sorted SoA tables (`vals`, `nodes`, `regions`):

| Layer | RVSDG Nodes / Metadata | Purpose |
|---|---|---|
| **Structured Control (Gamma / Theta)** | `If`, `Switch`, `For`, `While` | Preserves loop bounds, branch structure, and carried SSA values directly; never flattens to CFG until CPU `blaze-lir`. |
| **Functional & Compute Combinators** | `Source`, `Map`, `Filter`, `Zip`, `Reduce`, `Scan`, `Tile`, `SoaField`, `FusedPipeline` | Zero-allocation stream chains fused at tree level before codegen; pure combinator regions enforced by verifier. |
| **Explicit State & Uniformity** | `HlirTy::State`, `EffectMask`, `Uniformity::{Uniform, SubgroupUniform, ThreadVarying}`, `NumericPolicy`, `Barrier`, `GpuThreadId`, `GpuBuiltin` | Linear state edges forbid implicit side-effect reordering; `Barrier` under `ThreadVarying` control flow is rejected once at verify time. |

## Pipeline & Zero-Relooper Lowering

```text
blaze-body / blaze-cir ──▶ blaze-hlir (RVSDG) ──▶ verify_module (VerifiedHlir)
                                                        │
                                                        ▼
                                                  fuse_module (FusedPipeline)
                                                        │
                                                        ▼
                                            verify_safe_gpu_hlir (HlirGpuSafetyCert)
                                                   ┌────┴──────────────────────┐
                                                   ▼                           ▼
                                         lower_func_to_lir     emit_msl / emit_wgsl /
                                         (verified blaze-lir)  emit_spirv / emit_ptx
                                                               (direct structured GPU,
                                                                0 Relooper / 0 goto)
                                                                       │
                                                                       ▼
                                                               gpu::abi -> blaze-silicon
                                                               (live Apple Silicon Metal)
```

## Two-Step Deletion Path (Retiring Legacy GPU IRs)

1. **Step 1/2 — Retire `crates/gpu-macros/src/ir.rs` token parser (2,971 LOC):** route `#[gpu::vertex]`, `#[gpu::fragment]`, `#[gpu::kernel]`, and `#[gpu::helper]` bodies from typed `crates/blaze-body-lower::hlir` directly into `crates/blaze-hlir` RVSDG regions (replacing token-stream re-parsing with full Rust type checking and `#[blaze::reflect]` comptime).
2. **Step 2/2 — Completed: Deleted Beyond-Relooper structurizer (`crates/blaze-gpu-emit/src/structurize.rs`) & flat-CFG LIR GPU emitters:** MSL, WGSL, SPIR-V 1.6 (+ `validate_spirv`), PTX 8.4/8.7, and `verify_safe_gpu_hlir` now run directly over `crates/blaze-hlir` RVSDG regions; `blaze-tts` and `blaze-gpu-emit::hot_gpu` run directly on `blaze-hlir` with zero flat-CFG re-structurization.
