# mblaze 2-Stage Bootstrap Ladder

`mblaze` grows directly along the 2-stage `mrustc` path (no separate `blaze-seed` rewrite): strict
ISO C99 `mblaze` compiles a **pinned lean snapshot of `blaze-min`** directly to zero-UB ISO C99,
and is then **frozen permanently** once that snapshot compiles cleanly.

## Frozen-Snapshot + Auditable Portable Seed + DDC Architecture

1. **Freeze `mblaze` at one pinned `blaze-min` snapshot:** Once `mblaze` compiles the pinned lean
   `blaze-cli` (no `prove`, `repl`, `mcp`, `codemod`, or `deploy`), `tools/mblaze/` is frozen — zero
   ongoing C99 maintenance as Blaze evolves its language features.
2. **Stepping-stone chain + fast 1-hop portable seed:** Future releases advance along a pure-source
   stepping-stone chain (`mblaze -> v0.2 -> v0.3 -> ... -> latest`) and publish a fast 1-hop
   portable seed (WASM64/C) whose SHA-256 is provably derived from that chain.
3. **Diverse Double-Compiling (DDC) & Reproducible Attestation:**
   - `mblaze` emits 100% deterministic ISO C99 (zero timestamps, zero host paths, zero
     pointer-address-dependent ordering, verified across repeated runs in `verify_stage0.c`).
   - Compiling `mblaze` with two independent C99 compilers (e.g. Clang and GCC/TinyCC) under
     `SOURCE_DATE_EPOCH=0` must yield **byte-for-byte identical** emitted C99 and Stage-2/Stage-3
     release SHA-256 hashes.
4. **Zero-dep `verify_chain` (planned):** A tiny standalone C99 tool (`cc` + `git` only) that
   replays the stepping-stone chain (optionally with Clang vs GCC/TinyCC DDC) and prints
   `VERIFIED (SHA-256 match)` against any official release binary.

## Bottom-Up Crate Ladder

| Rung | Target | Status | Notes |
| --- | --- | --- | --- |
| **0** | `tools/mblaze/` Stage-0 + Milestone 2 (10 `.rs` tests) | **VERIFIED** | 10/10 pass under `-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -fsanitize=address,undefined` + deterministic C99 check |
| **1** | `crates/blaze-own` + `crates/blaze-mem` (leaf crates) | **NEXT** | Probed 7 real `.rs` files; exact gap checklist below |
| **2** | `crates/blaze-format` | PLANNED | Binary record schemas, checksums, slices |
| **3** | `crates/parser` + `crates/blaze-zir` | PLANNED | Front-end lexer/parser/ZIR |
| **4** | `crates/blaze-ty` | PLANNED | Type checking & trait solver |
| **5** | `crates/blaze-air` + `crates/blaze-emit` | PLANNED | AIR lowering & codegen |
| **6** | `crates/blaze-cas` + lean `blaze-cli` (`blaze-min`) | PLANNED | Exclude `prove`/`repl`/`mcp`/`codemod`/`deploy`; **freeze `mblaze` here** |
| **7** | Stage-2 == Stage-3 fixpoint + Clang/GCC DDC + `verify_chain` | PLANNED | Reproducible release attestation (`SOURCE_DATE_EPOCH=0`) |

## Rung-1 Empirical Gap Checklist (from Real Leaf-File `--check` Probes)

Measured directly via `/tmp/mblaze --check` on 7 real leaf files:

| File | Exact Hit | Milestone-3 Feature Needed |
| --- | --- | --- |
| `crates/blaze-mem/src/align.rs:16` | `macro_rules! align_fns { ($t:ty, ...) => ... }` | Token-tree `macro_rules!` expander (`$` metavariables + item/expr invocations) |
| `crates/blaze-mem/src/model.rs:29` | `while let Some(item) = stack.pop(table)` | `if let` and `while let` pattern conditions |
| `crates/blaze-mem/src/sync.rs:52` | `Err(OnceCellError::Failed(error)) => ...` | Nested patterns inside tuple/struct variant payloads |
| `crates/blaze-own/src/cow.rs:10` | `type Owned: Borrow<Self>;` inside `trait` | Associated types in `trait` / `impl` + `Self::Assoc` projection |
| `crates/blaze-own/src/error.rs:20` | `Cap { what, .. } \| Refused { what, .. } => ...` | Or-patterns (`Pat1 \| Pat2`) in `match` arms |
| `crates/blaze-own/src/found.rs:37` | `f: impl FnOnce(T) -> U` | `impl Trait` parameter/return sugar + `Fn`/`FnMut`/`FnOnce` callable trait syntax |
| `crates/blaze-own/src/plant.rs:58` | `std::thread_local! { ... }` + `const { ... }` | Item-position macro calls (`path::mac! { ... }`) + inline `const { ... }` blocks |
| *(cross-file)* | `core::alloc::Layout`, `core::ptr`, `core::mem`, `core::cell::Cell`, `panic!`, `debug_assert!` | Minimal C99-backed `core` prelude shim crate for Rung 1 |
