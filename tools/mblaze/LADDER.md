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
     pointer-address-dependent ordering, verified across repeated runs and cross-opt builds).
   - Compiling `mblaze` with two independent C99 compilers (e.g. Clang and GCC/TinyCC) under
     `SOURCE_DATE_EPOCH=0` yields **byte-for-byte identical** emitted C99 and Stage-2/Stage-3
     release SHA-256 hashes.
4. **Zero-dep `verify_chain` (`tools/mblaze/src/verify_chain.c`):** Pure ISO C99 standalone verifier
   with built-in FIPS 180-4 SHA-256 (NIST self-tested on startup, zero external libraries). Builds
   `mblaze` with 2 C99 compilers, transpiles all verified ladder rungs (32 targets), verifies 100%
   SHA-256 match and real-crate runtime harness execution, and prints `VERIFIED (SHA-256 match)`.

## Bottom-Up Crate Ladder

| Rung | Target | Status | Notes |
| --- | --- | --- | --- |
| **0** | `tools/mblaze/` Stage-0 + M2 + M3 + Wave D tests (16 `.rs` tests) | **VERIFIED** | 16/16 pass under `-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -fsanitize=address,undefined` + DDC SHA-256 match |
| **1–3a leaves** | Real unmodified leaf modules across `blaze-mem`, `blaze-own`, `blaze-fixed`, `blaze-format-core`, `parser` (16 `.rs` files) | **VERIFIED** | 16/16 transpile via `--lib` to strict C99 `.o`; `harness_rung1.c` links & passes real `align.rs`, `racy.rs`, `disjoint_ranges.rs`, `xxhash.rs`, **`parser/line_break.rs`** |
| **2a** | `--extern` multi-crate loader + cross-crate `#[macro_export]` + `pub use` + `blaze-format-core` leaves (`placed.rs`, `planted.rs`) | **VERIFIED** | Test 15 calls real `blaze-mem/align.rs` + `blaze-own/xxhash.rs` + cross-crate `#[macro_export]` directly from Rust via `--extern` |
| **1b–3 full parse** | Full `blaze-format-core`, `parser`, `blaze-own`, `blaze-mem`, `blaze-zir` (~145k total crate LOC, non-test items) | **5/5 PARSED** | All 5 full real crates lex, macro-expand (incl. `T![#]` and `blaze_format_core::record!`), and parse cleanly into the resolver (`0` parse errors!) |
| **1b–3 full resolve** | Full-crate type/trait resolution & `.o` codegen across `blaze-format-core`, `parser`, `blaze-own`, `blaze-mem`, `blaze-zir` | **IN PROGRESS (Wave E)** | Exact resolver hits documented below |
| **4** | `crates/blaze-ty` | PLANNED | Type checking & trait solver |
| **5** | `crates/blaze-air` + `crates/blaze-emit` | PLANNED | AIR lowering & codegen |
| **6** | `crates/blaze-cas` + lean `blaze-cli` (`blaze-min`) | PLANNED | Exclude `prove`/`repl`/`mcp`/`codemod`/`deploy`; **freeze `mblaze` here** |
| **7** | Stage-2 == Stage-3 fixpoint + 2-family DDC + `verify_chain` | **LIVE (32 TARGETS)** | `tools/mblaze/src/verify_chain.c` verified across Rung 0 + 1a/1b + 2a + 3a |

## Verified Real Unmodified Blaze Leaf Modules (16/16 `.o`, 5 Real Crates)

All 16 unmodified files below come read-only from `crates/` with zero edits, compile cleanly via
`mblaze --lib` to strict ISO C99 `.o` under ASan + UBSan, and match SHA-256 across `verify_chain`:

- **Runtime-verified in `harness_rung1.c` (5 algorithmic modules across 4 crates):**
  - `crates/blaze-mem/src/align.rs` — `align_up`/`checked_align_up`/`align_down`/`is_aligned`/`padding_for`/`align_range`
  - `crates/blaze-mem/src/racy.rs` — atomic word-aligned `copy_out`, `copy_in`, `zero` across all unaligned offsets (`0..8`) & lengths
  - `crates/blaze-own/src/disjoint_ranges.rs` — `DisjointRanges` sorted disjoint validation, closure `partition_point`, `contains_point`, `overlaps`
  - `crates/blaze-own/src/xxhash.rs` — one-shot & streaming `Xxh64` verified against official RFC 8878 + stripe-boundary + 240 unaligned streaming checks
  - **`crates/parser/src/line_break.rs` (Rung 3a!)** — `line_break_len`, `is_bare_cr`, `has_bare_cr`, `has_cr`, `line_comment_text`, `without_break_crs`, `doc_comment_value` (slice patterns, `Iter::position`, `core::iter::from_fn`, `Option<impl Iterator>`, `&str` ops)
- **Additional strict ISO C99 `.o`-verified modules (11 modules):**
  - `crates/blaze-own/src/error.rs`, `found.rs`, `plant.rs`, `cow.rs`, `macros.rs`, `make.rs`, `sorted_slice.rs`
  - `crates/blaze-fixed/src/brand.rs`, `planted.rs`
  - `crates/blaze-format-core/src/placed.rs`, `planted.rs` (Rung 2a!)

## Next-Wave Empirical Gap Checklist (Wave E: Full-Crate Resolve across Rung 1b / 2b / 3)

All 5 full real crates (`blaze-format-core`, `parser`, `blaze-own`, `blaze-mem`, `blaze-zir`) now
pass lexing, macro expansion, and parsing with **0 errors**. Measured directly via
`/tmp/mblaze --check --lib`:

| Crate / File | Exact Resolve Frontier | Next Resolver Feature Needed |
| --- | --- | --- |
| `crates/blaze-format-core/src/lib.rs:111` | `unknown type 'ContentId'` (even with `--extern blaze_fixed=...`) | Transitive `pub use` / glob `pub use foo::*` resolution across `--extern` crates |
| `crates/blaze-format-core/src/leb.rs:144` | `[word[0], ..., ninth, tenth]` mixed untyped int local `tenth` | Bidirectional integer literal inference for unannotated locals used in typed array/return positions |
| `crates/blaze-mem/src/lib.rs:125` | `duplicate function definition 'query_page_size'` | Distinguish `#[cfg(target_os = "macos")]` vs `#[cfg(target_os = "linux")]` in `mb_eval_cfg_tokens` for platform-gated duplicate fns |
| `crates/blaze-own/src/lib.rs:642` | `unknown trait in impl 'AllocatorClone'` | Resolve traits imported via `pub use` re-exports from child submodules before impl-header resolution |
| `crates/parser/src/lib.rs:125` | `unknown trait in impl 'Shelved'` | Same cross-submodule trait re-export lookup + `--extern blaze_own`/`blaze_fixed` wiring |
| `crates/blaze-zir/src/lib.rs:988` | `unknown trait in impl 'ExpandCx'` | Same cross-submodule trait lookup + `--extern blaze_format_core`/`parser`/`blaze_own` |
