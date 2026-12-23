# Typed shaders

## Today

Replace the [token parser](/packages/gpu-macros/src/ir.rs) with
direct lowering from the typed shader front end to
[GPU AIR](src/gpu.rs). Preserve loop bounds,
branch regions and effect order so the verifier can check barriers before
any backend discards that structure.
