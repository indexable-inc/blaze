# Blaze v0.2 Interactive WebGPU Walkthrough

An ultra-simple, click-through WebGPU walkthrough of **Blaze v0.2** powered by **real WGSL shaders emitted from Rust by Blaze's own `gpu::emit` compiler** (`site/v0.2/shaders/`).

## Run Locally

```bash
bun site/v0.2/serve.mjs
# Open http://localhost:4321/ in Chrome or Safari (WebGPU enabled)
```

Click anywhere (or press `Space`, `→`, `←`, or `1`–`7`) to step through. Click `WebGPU · Blaze WGSL` in the bottom-right corner to inspect the exact WGSL and Metal shaders emitted from Rust.

## Re-emit WGSL & Metal Shaders from Rust via Blaze

```bash
blaze test --manifest-path apps/Cargo.toml -p blaze-v02-shaders
```

This runs `blaze test --manifest-path apps/Cargo.toml -p blaze-v02-shaders` (`#![no_std]` library using `gpu::emit::emit_wgsl_pipeline` + `gpu::emit::emit_msl`) to verify the generated shaders:
- `gen/compute.wgsl` — 12,288-particle GPU compute simulation kernel (`@compute @workgroup_size(64, 1, 1)`)
- `gen/render.wgsl` — instanced soft-glow particle vertex + fragment shaders
- `gen/render.metal` — identical shader module emitted to Metal 2.4

## Updating Benchmark Targets

Edit `site/v0.2/config.json` and set `"placeholder": false` when final v0.2 numbers are locked.
