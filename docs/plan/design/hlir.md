---
status: plan
summary: "Unified RVSDG-based High-Level IR (`crates/blaze-hlir`) between `blaze-body` and `blaze-lir`: structured `If`/`For`/`While`/`Switch` regions, functional `Map`/`Filter`/`Reduce`/`Scan`/`Zip`/`Tile`/`SoaField` combinator fusion, uniformity & linear state-edge verification, `blaze-cir` unification, direct MSL/WGSL/LIR lowering without Relooper, and the 2-step deletion path for `crates/gpu-macros/src/ir.rs` and `crates/blaze-gpu-emit/src/structurize.rs`."
date: 2026-12-06
phase: partial
built: [crates/blaze-hlir, crates/blaze-cir/src/hlir_bridge.rs]
---
# Unified Structured `blaze-hlir` (RVSDG)

## Today

Slice 1/3 of `crates/blaze-hlir` is built, verified, and wired to a live production caller in `crates/blaze-cir/src/hlir_bridge.rs`:

- **RVSDG Core (`crates/blaze-hlir/src/ir.rs`):** `#![no_std]`, `#![forbid(unsafe_code)]`, `#![blaze::sans_io]`, zero-stored-allocator Struct-of-Arrays tables (`UnmanagedSoa` + `UnmanagedVec` + `UnmanagedString`) representing nested `If`/`Switch`/`For`/`While` regions, functional combinators (`Source`, `Map`, `Filter`, `Zip`, `Reduce`, `Scan`, `Tile`, `SoaField`, `FusedPipeline`), explicit `HlirTy::State` effect tokens, `Uniformity` lattice, and `NumericPolicy`.
- **Single-Pass Verifier (`crates/blaze-hlir/src/verify.rs`):** iterative RVSDG verifier checking region-tree integrity, lexical scoping, types, linear state-token discipline, and convergent GPU barriers (`NonUniformBarrier`), minting a BLAKE3-digested Rule-74 `VerifiedHlir` proof token.
- **Tree-Level Combinator Fusion (`crates/blaze-hlir/src/fuse.rs`):** collapses `Map ∘ Filter ∘ Map ∘ Reduce`/`Scan`/`Zip` chains into a single zero-allocation `FusedPipeline` loop with dead-node elimination and `FusionStats { fused_stages, loops_eliminated, pipelines_created, dead_nodes_eliminated }`.
- **Live `blaze-cir` Unification (`crates/blaze-hlir/src/cir_bridge.rs`, `crates/blaze-cir/src/hlir_bridge.rs`):** `blaze-cir`'s `ComputeGraph` implements `CirGraphSource` and lowers directly into `blaze-hlir` → fusion → verified `blaze-lir` + structured MSL/WGSL.
- **Direct Backends (`crates/blaze-hlir/src/lower_lir.rs`, `crates/blaze-hlir/src/lower_gpu.rs`):** lowers verified RVSDG directly to verified CPU `blaze-lir::Func` and directly to structured **MSL** and **WGSL** with zero Relooper and zero `goto`/state-machine loops.
- Not built: direct `crates/blaze-body` → `crates/blaze-hlir` front-end lowering for `#[gpu::kernel]`/`#[gpu::vertex]`/`#[gpu::fragment]` and SPIR-V/PTX emission directly over `crates/blaze-hlir` (Slices 2/3 and 3/3 below).

## Representation: Regionalized Value State Dependence Graph (RVSDG)

Every `HlirFunc` owns a tree of `RegionId`s stored in three alignment-sorted SoA tables (`vals`, `nodes`, `regions`):

| Layer | RVSDG Nodes / Metadata | Purpose |
|---|---|---|
| **Structured Control (Gamma / Theta)** | `If`, `Switch`, `For`, `While` | Preserves loop bounds, branch structure, and carried SSA values directly; never flattens to CFG until CPU `blaze-lir`. |
| **Functional & Compute Combinators** | `Source`, `Map`, `Filter`, `Zip`, `Reduce`, `Scan`, `Tile`, `SoaField`, `FusedPipeline` | Zero-allocation stream chains fused at tree level before codegen; pure combinator regions enforced by verifier. |
| **Explicit State & Uniformity** | `HlirTy::State`, `EffectMask`, `Uniformity::{Uniform, SubgroupUniform, ThreadVarying}`, `NumericPolicy`, `Barrier`, `GpuThreadId` | Linear state edges forbid implicit side-effect reordering; `Barrier` under `ThreadVarying` control flow is rejected once at verify time. |

## Pipeline & Zero-Relooper Lowering

```text
blaze-body / blaze-cir ──▶ blaze-hlir (RVSDG) ──▶ verify_module (VerifiedHlir)
                                                        │
                                                        ▼
                                                  fuse_module (FusedPipeline)
                                                   ┌────┴────────────────┐
                                                   ▼                     ▼
                                         lower_func_to_lir       emit_msl / emit_wgsl
                                         (verified blaze-lir)   (direct structured GPU,
                                                                 0 Relooper / 0 goto)
```

## Two-Step Deletion Path (Retiring Legacy GPU IRs)

Once all GPU kernels and shaders lower through `crates/blaze-hlir`:

1. **Step 1/2 — Delete `crates/gpu-macros/src/ir.rs` token parser (2,971 LOC):** route `#[gpu::vertex]`, `#[gpu::fragment]`, `#[gpu::kernel]`, and `#[gpu::helper]` bodies from typed `crates/blaze-body` directly into `crates/blaze-hlir` RVSDG regions (replacing token-stream re-parsing with full Rust type checking and `#[blaze::reflect]` comptime).
2. **Step 2/2 — Delete Beyond-Relooper structurizer (`crates/blaze-gpu-emit/src/structurize.rs`):** emit MSL, WGSL, SPIR-V, and PTX directly from `crates/blaze-hlir` structured RVSDG regions (retaining `crates/blaze-gpu-emit`'s binary SPIR-V encoder and safety certificate checks over `VerifiedHlir`), eliminating flat-CFG re-structurization from the GPU path entirely.
