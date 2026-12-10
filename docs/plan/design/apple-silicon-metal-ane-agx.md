---
status: plan
phase: partial
built: [crates/blaze-silicon, crates/blaze-air, crates/blaze-gpu-emit, crates/blaze-hw-probe, crates/gpu/examples/poc_2040_renderer.rs, crates/gpu/examples/silicon_bench.rs]
summary: "Live Apple Silicon compute drivers (Metal 4 GPU + Apple Neural Engine via crates/blaze-silicon) and the zero-throwaway path from macOS MSL 2.4 + CoreML MIL 1.3 to bare-metal Blaze OS native Apple AGX GPU ISA and ANE descriptors, skipping undocumented Apple AIR."
date: 2026-12-03
---
# Apple Silicon Compute: Metal 4 GPU, Apple Neural Engine & Bare-Metal AGX

## Problem & Goal

Run Blaze's 2040 compute stack (`crates/blaze-air` + `crates/blaze-gpu-emit` + `gpu::abi` + `crates/blaze-hw-probe`, see [unified-compute-pl.md](unified-compute-pl.md) / `docs/plan/design/unified-compute-pl.md`) live on real Apple Silicon hardware today — both the **macOS Metal 4 GPU** and the **Apple Neural Engine (ANE)** — while preserving a straight, zero-throwaway path to a bare-metal **Blaze OS running natively on Apple Silicon MacBooks**.

## Today

- **`crates/blaze-silicon`**: Thin, `#![no_std]`, zero-external-dep macOS drivers over:
  - `Metal.framework`: Aaltonen single-root-pointer `[[buffer(0)]]`, `StorageModeShared` unified memory, 64-bit `gpuAddress` pointers with explicit `useResource` residency, hardware `GPUStartTime`/`GPUEndTime` timestamps, and content-addressed `MTLBinaryArchive` AGX pipeline caching.
  - `AppleNeuralEngine.framework`: `_ANEInMemoryModel` executing CoreML MIL 1.3 from `crates/blaze-gpu-emit/src/lower_ane.rs` (both weightless `matmul` and `BLOBFILE`-weighted native `1x1 conv`) directly over 64-byte aligned `IOSurface` buffers.
- **Hardware-accelerated `crates/blaze-gpu-emit/src/compute_gpu.rs`**: Emits Apple Silicon hardware `simdgroup_float8x8` MatMul and register-resident SIMD-cooperative FlashAttention kernels directly from the AIR compute graph.
- **Metal 4.1 per-core GPU Neural Accelerator codegen (`crates/blaze-gpu-emit/src/compute_gpu.rs`)**: Emits `MslTarget::Msl41NeuralAccelerator` kernels using `mpp::tensor_ops::matmul2d` (`128x64` FP16/BF16, `64x128` FP32-relaxed & `sw=16` INT8, `64x64` FP32-strict & `metal_fp8_e4m3_format` FP8), zero-SRAM zero-barrier `execution_simdgroup` FlashAttention-3 with deferred-margin exact online softmax (`tm > mo + MARGIN`, hardware `reduce_rows`, `map_iterator`, and `get_left_input_cooperative_tensor` across FP16, FP32-strict, and FP32-relaxed, falling back to `BQ=32` `execution_simdgroups<4>` for causal/non-divisible shapes), and L2-cache 2D group swizzling directly from the AIR compute graph.
- **Automated L2 swizzle & Neural Accelerator schedule synthesis (`crates/blaze-hw-probe`)**: Synthesizes L2-cache 2D group swizzle factors (`l2_swizzle_group_m`) and per-core GPU Neural Accelerator schedules (`use_neural_accelerator`) from probed `HardwareProfile` neural-accelerator capabilities.
- **Live Metal 4.0/4.1 & Neural Accelerator probing (`crates/blaze-silicon`)**: Supports explicit `MetalLanguageVersion::V4_0` / `MetalLanguageVersion::V4_1` compilation and live per-core GPU Neural Accelerator + SFU roofline probing (`peak_na_fp16_tflops`, `peak_na_fp32_relaxed_tflops`, `peak_na_int8_tops`, `peak_sfu_gexp2_per_sec`) into `crates/blaze-hw-probe`'s `calibrate_profile`.
- **Direct NVIDIA PTX 8.7 backend (`crates/blaze-gpu-emit/src/compute_ptx.rs`)**: Emits `sm_90a` (Hopper) and `sm_100a` (Blackwell) PTX 8.7 directly from the same AIR compute graph, without a SPIR-V intermediate on NVIDIA.
- **Live hardware probing (`blaze_silicon::probe_live`)**: Runs live MSL 2.4 memory bandwidth, FP32 FMA throughput, `simdgroup_float8x8` matrix throughput, dispatch overhead, and SRAM/DRAM pointer-chase microbenchmarks directly into `crates/blaze-hw-probe`'s `calibrate_profile`.
- **Live Metal 3D renderer (`crates/gpu/examples/poc_2040_renderer.rs`)**: Renders the 3D raytraced scene live on Metal GPU with `--metal` (`--1280x720`, `--1920x1080`, `--ssaa4`).
- **Live 3-engine benchmark & theoretical-floor dashboard (`crates/gpu/examples/silicon_bench.rs`)**: Benchmarks `MatMul` and `FusedFlashAttention` live across CPU, Metal GPU, Metal 4.1 per-core GPU Neural Accelerators (4096³ FP32 strict/relaxed, FP16, BF16, and INT8 MatMul; B=16 S=4096 FP32 strict/relaxed & FP16 FlashAttention-3 tracked against the live-measured Amdahl GEMM+SFU `exp2` physical floor), and Apple ANE (2048³ & batched B=8 1024³ `matmul` plus `BLOBFILE`-weighted native `1x1 conv` single-layer `C=2048 S=4096` and 8x-chained `2048³` FP16 vs the 19 TFLOPS FP16 ANE ceiling, plus cold/warm `MTLBinaryArchive` AGX caching and Hopper/Blackwell PTX 8.7 emission) from a single AIR compute graph.

## Why Blaze Skips Apple AIR (MSL 2.4 on macOS + Direct Apple AGX ISA for Bare-Metal OS)

| Target Format | Stability | Bare-Metal OS Suitability | Compile Speed | Maintenance Cost |
|---|---|---|---|---|
| **MSL 2.4** (Tier 1 — macOS) | High (public, versioned Apple spec) | None (requires macOS Metal driver) | Fast with `MTLBinaryArchive` cache; cold pass via `MTLCompilerService` | Low (text emission from `crates/blaze-gpu-emit`) |
| **Apple AIR (`.metallib`)** (Skipped) | Poor (undocumented LLVM-bitcode dialect; breaks across macOS releases) | None (requires closed-source `MTLCompilerService` to lower to AGX) | Skips MSL front end only; still hits `MTLCompilerService` back end | High (chasing undocumented bitcode/metadata/intrinsic churn) |
| **Direct Apple AGX GPU ISA** (Tier 2 — Bare-Metal OS) | Hardware-fixed per Apple Silicon generation (M1–M4+ AGX) | Native (runs directly on ASC/AGX firmware ring, zero macOS) | Sub-millisecond direct emission from `blaze-emit` (zero LLVM) | Bounded, permanent investment (real machine ISA, zero throwaway) |

### AIR Is Not Hardware ISA

Apple AIR is an undocumented, macOS-proprietary LLVM-bitcode dialect consumed exclusively by Apple's closed-source `MTLCompilerService` driver. On a bare-metal MacBook OS, there is no Metal driver to consume AIR. Investing in hand-emitting AIR buys version fragility across macOS releases with zero bare-metal reuse.

### Two-Tier Execution Seam

1. **Tier 1 — macOS (today):** Emit public, stable **MSL 2.4** (with optional content-addressed `MTLBinaryArchive` caching to eliminate repeat `MTLCompilerService` startup latency) for the GPU, and **CoreML MIL 1.3** for the ANE, submitted through `crates/blaze-silicon`.
2. **Tier 2 — Bare-Metal Blaze OS on MacBooks (endgame):** Swap *only* the bottom emitter and driver beneath the exact same `crates/blaze-air` + `gpu::abi` seam:
   - **GPU:** `crates/blaze-air` → `blaze-emit` native **Apple AGX GPU ISA** (following the Asahi Linux / Mesa AGX hardware ISA model: direct USC ALU/texture/memory/barrier codegen, without LLVM, Apple AIR or Metal) submitted to the ASC/AGX GPU coprocessor firmware ring over unified physical memory.
   - **ANE:** `crates/blaze-air` → native ANE DMA + microcode command descriptors over unified memory.
   - **CPU:** `crates/blaze-air` → `blaze-emit` ARM64 + Apple AMX/SME matrix coprocessor instructions.

## Invariants & Non-Negotiables

- **No silent CPU fallback (`no-fallback`):** If Metal, ANE, or AGX device init, shader/MIL compilation, residency, or command submission fails, return a typed error naming the engine and failing step immediately; never silently fall back to CPU execution.
- **Strict sans-IO / driver separation:** All compute IR lowering, e-graph fusion, placement, hardware modeling, and ABI layout stay in `#![blaze::sans_io]` cores (`crates/blaze-air`, `crates/blaze-gpu-emit`, `gpu::abi`, `crates/blaze-hw-probe`); OS framework calls and hardware ring submission live strictly inside thin `#![blaze::driver]` silicon crates (`crates/blaze-silicon` on macOS, native AGX/ANE drivers on bare-metal Blaze OS).
- **Single root-pointer ABI across tiers:** The Aaltonen single-root-pointer `[[buffer(0)]]` unified-memory ABI is identical across macOS Metal and bare-metal AGX so compiled kernels, descriptor heaps, and frame allocators require zero rewrite when switching from Tier 1 to Tier 2.
