---
status: plan
summary: "Lower typed shaders directly to structured GPU AIR."
date: 2026-12-06
phase: partial
built: [packages/gpu-emit/src/gpu.rs]
---
# Typed shaders

## Today

See `packages/gpu-emit/src/gpu.rs`.

Replace the [token parser](../../../packages/gpu-macros/src/ir.rs) with
direct lowering from the typed shader front end to
[GPU AIR](../../../packages/gpu-emit/src/gpu.rs). Preserve loop bounds,
branch regions and effect order so the verifier can check barriers before
any backend discards that structure.
