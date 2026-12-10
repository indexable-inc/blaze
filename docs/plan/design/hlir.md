---
status: current
summary: "Structured GPU AIR in blaze-air, with verification, combinator fusion and direct LIR, MSL, WGSL, SPIR-V and PTX lowering in blaze-gpu-emit."
date: 2026-12-06
---
# Structured GPU AIR

## Today

- `crates/blaze-air/src/gpu.rs` stores nested `If`, `Switch`, `For` and `While` regions and
  combinators such as `Map`, `Filter`, `Scan` and `Reduce`. The struct-of-arrays tables keep
  values, nodes and regions separately.
- `crates/blaze-gpu-emit/src/verify.rs` checks region structure, scopes, operand types, linear state
  tokens and uniformity. `verify_safe_gpu_air` also checks shared-memory limits and loop bounds
  to produce a `VerifiedSafeGpuAir` proof.
- `crates/blaze-gpu-emit/src/fuse.rs` combines eligible pipelines into a single
  `FusedPipeline` loop to cut memory traffic.
- `crates/blaze-gpu-emit` lowers structured regions to CPU LIR or emits MSL, WGSL, SPIR-V and
  PTX directly. The GPU backends retain the region tree through emission.
- `crates/blaze-tts/src/gpu_vocoder.rs` uses the verifier and the WGSL and MSL emitters to
  seal kernels as `bstd::gpu::SafeKernelRef`. Shader hot reload uses
  `crates/blaze-gpu-emit/src/hot_gpu.rs`.

## Representation: Regionalized Value State Dependence Graph (RVSDG)

Each `AirGpuFunc` has a root region. Nested regions preserve loop bounds, branch structure and
loop-carried values. Explicit state tokens order effects, and the verifier rejects barriers in
divergent control flow.

## Pipeline & Zero-Relooper Lowering

```text
GPU AIR → region verification → combinator fusion
                                    │
                      ┌─────────────┴──────────────┐
                      ▼                            ▼
                 CPU LIR lowering          GPU safety verification
                                                    │
                                                    ▼
                                           MSL / WGSL / SPIR-V / PTX
```

Routing the typed shader front end directly into GPU AIR remains planned. The shader attribute
macros still use the token parser in `crates/gpu-macros/src/ir.rs`.
