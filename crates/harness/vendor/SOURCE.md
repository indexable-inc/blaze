# Pure-Rust layout & module ABI crates (vendored)

- The external C Flecs runtime and bindings (`hyperion-flecs-c`, `hyperion-ecs-sys`, `hyperion-ecs`, `hyperion-ecs-core`)
  were removed: `crates/harness/` runs natively on Blaze's own `#![no_std]`, `#![forbid(unsafe_code)]` ECS (`crates/blaze-ecs/`).
- Kept pure-Rust crates (originally from hyperion `crates/core` at commit `d428da7`, zero C code):
  `hyperion-layout` (layout recipes and Wyhash layout hashes; package `hyperion-abi-layout`), `hyperion-abi`,
  `hyperion-api-layouts`, `hyperion-panic`, `hyperion-wyhash`, and `hyperion-manifest-types` (the data-only module
  manifest exported by `harness-native-api`).

# cef-dll-sys (the embedded browser's CEF bindings)

- Copied from tauri-apps/cef-rs (`sys/`, the `dev` branch at version `156.3.0+156.0.15`, fetched 2026-11-06), licence
  Apache-2.0 OR MIT (LICENSE-APACHE, LICENSE-MIT beside it): `src/bindings/aarch64_apple_darwin.rs` unchanged (bindgen's
  output for CEF 156.0.15's C API). Dropped: every other target's bindings, `wrapper.h`, the download and cmake build.
- `build.rs` is ours: it reads the pinned CEF `scripts/cef.py` fetched and verified, and compiles only
  `libcef_dll/wrapper/libcef_dll_dylib.cc` with `cc` (crates/harness/harness-browser/README.md). `src/lib.rs` is cut to the
  bindings, `FRAMEWORK_PATH` and `get_cef_dir`. `[patch.crates-io]` in the workspace makes the `cef` crate use it.
