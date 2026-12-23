# Typed shaders

## Today

Replace the [token parser](/packages/gpu-macros/src/ir.bl) with
direct lowering from the typed shader front end to
[GPU AIR](src/gpu.bl). Preserve loop bounds,
branch regions and effect order so the verifier can check barriers before
any backend discards that structure.
