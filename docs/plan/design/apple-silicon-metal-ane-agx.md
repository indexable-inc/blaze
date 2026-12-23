---
status: plan
phase: partial
built: [packages/silicon]
summary: Target Apple GPU instructions and Neural Engine descriptors directly on bare metal.
date: 2026-12-03
---
# Apple Silicon without macOS

## Today

See `packages/silicon`.

The [macOS drivers](../../../packages/silicon/src/lib.rs) rely on Apple frameworks.
Emitting Apple's undocumented AIR would still require its compiler service to turn
bitcode into GPU instructions. That service is absent on bare metal.

## Native drivers

Keep the compute graph and single root pointer in unified memory across both targets.
Emit AGX instructions and submit them to the GPU firmware ring. For the Neural Engine,
emit DMA and microcode descriptors. Keep lowering and placement pure so only submission
and device access depend on the driver. Report the engine and failed step on error.
