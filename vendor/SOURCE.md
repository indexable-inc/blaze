# Pure-Rust layout & module ABI crates (vendored)

- The external C Flecs runtime and bindings (`hyperion-flecs-c`, `hyperion-ecs-sys`, `hyperion-ecs`, `hyperion-ecs-core`)
  were removed: `packages/harness/` runs natively on Blaze's own `#![no_std]`, `#![forbid(unsafe_code)]` ECS (`packages/ecs/`).
- Kept pure-Rust crates (originally from hyperion `crates/core` at commit `d428da7`, zero C code):
  `hyperion-layout` (layout recipes and Wyhash layout hashes; package `hyperion-abi-layout`), `hyperion-abi`,
  `hyperion-api-layouts`, `hyperion-panic`, `hyperion-wyhash`, and `hyperion-manifest-types` (the data-only module
  manifest exported by `harness-native-api`).

# cef-dll-sys (the embedded browser's CEF bindings)

- Copied from tauri-apps/cef-rs (`sys/`, the `dev` branch at version `156.3.0+156.0.15`, fetched 2026-11-06), licence
  Apache-2.0 OR MIT (LICENSE-APACHE, LICENSE-MIT beside it): `src/bindings/aarch64_apple_darwin.rs` (bindgen's
  output for CEF 156.0.15's C API). Dropped: every other target's bindings, `wrapper.h`, the download and cmake build.
- Group the framework declarations in `framework!` to generate the typed table and forwarding functions from the same signatures.
  `src/loader.rs` resolves the bundled framework at runtime. The separate loader and sandbox helpers are not framework exports.
  Keep the declaration groups separate when refreshing bindgen output.
