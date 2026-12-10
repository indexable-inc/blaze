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
   `mblaze` with 2 C99 compilers, transpiles all verified ladder rungs (30 targets), verifies 100%
   SHA-256 match and real-crate runtime harness execution, and prints `VERIFIED (SHA-256 match)`.

## Bottom-Up Crate Ladder

| Rung | Target | Status | Notes |
| --- | --- | --- | --- |
| **0** | `tools/mblaze/` Stage-0 + M2 + M3 + Rung-1b/2 tests (15 `.rs` tests) | **VERIFIED** | 15/15 pass under `-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -fsanitize=address,undefined` + DDC SHA-256 match |
| **1a+1b leaves** | Real unmodified leaf modules across `blaze-mem`, `blaze-own`, `blaze-fixed` (13 `.rs` files) | **VERIFIED** | 13/13 transpile via `--lib` to strict C99 `.o`; `harness_rung1.c` links & passes real `align.rs`, `racy.rs`, `disjoint_ranges.rs`, `xxhash.rs` |
| **2a** | `--extern` multi-crate loader + cross-crate `#[macro_export]` + `pub use` + `blaze-format-core` leaves (`placed.rs`, `planted.rs`) | **VERIFIED** | Test 15 calls real `blaze-mem/align.rs` + `blaze-own/xxhash.rs` + cross-crate `#[macro_export]` directly from Rust via `--extern` |
| **1b full** | Full `crates/blaze-own/src/lib.rs` (~48k LOC) + `crates/blaze-mem/src/lib.rs` (~25k LOC) | **IN PROGRESS** | First 15+ files of `blaze-own` (`alloc_ref`, `arc`, `btree`, `cap`, `frame_vec`, ...) and first 6+ files of `blaze-mem` (`align`, `arena`, `blocks`, `chunk_bump`, ...) already parse cleanly; exact remaining hits below |
| **2b full** | Full `crates/blaze-format-core` + `crates/blaze-format` | **IN PROGRESS** | All 2,300+ lines of `derive_record.rs` parse cleanly; exact remaining hits below |
| **3** | `crates/parser` + `crates/blaze-zir` | **PROBED** | `cook.rs`, `event.rs`, `asm.rs` parse cleanly; exact remaining hits below |
| **4** | `crates/blaze-ty` | PLANNED | Type checking & trait solver |
| **5** | `crates/blaze-air` + `crates/blaze-emit` | PLANNED | AIR lowering & codegen |
| **6** | `crates/blaze-cas` + lean `blaze-cli` (`blaze-min`) | PLANNED | Exclude `prove`/`repl`/`mcp`/`codemod`/`deploy`; **freeze `mblaze` here** |
| **7** | Stage-2 == Stage-3 fixpoint + 2-family DDC + `verify_chain` | **LIVE (30 TARGETS)** | `tools/mblaze/src/verify_chain.c` verified across Rung 0 + 1a/1b + 2a |

## Verified Real Unmodified Blaze Leaf Modules (15/15 `.o`, 4 Real Crates)

All 15 unmodified files below come read-only from `crates/` with zero edits, compile cleanly via
`mblaze --lib` to strict ISO C99 `.o` under ASan + UBSan, and match SHA-256 across `verify_chain`:

- **Runtime-verified in `harness_rung1.c` (4 algorithmic modules):**
  - `crates/blaze-mem/src/align.rs` — `align_up`/`checked_align_up`/`align_down`/`is_aligned`/`padding_for`/`align_range`
  - `crates/blaze-mem/src/racy.rs` — atomic word-aligned `copy_out`, `copy_in`, `zero` across all unaligned offsets (`0..8`) & lengths
  - `crates/blaze-own/src/disjoint_ranges.rs` — `DisjointRanges` sorted disjoint validation, closure `partition_point`, `contains_point`, `overlaps`
  - `crates/blaze-own/src/xxhash.rs` — one-shot & streaming `Xxh64` verified against official RFC 8878 + stripe-boundary + 240 unaligned streaming checks
- **Additional strict ISO C99 `.o`-verified modules (11 modules):**
  - `crates/blaze-own/src/error.rs`, `found.rs`, `plant.rs`, `cow.rs`, `macros.rs`, `make.rs`, `sorted_slice.rs`
  - `crates/blaze-fixed/src/brand.rs`, `planted.rs`
  - `crates/blaze-format-core/src/placed.rs`, `planted.rs` (Rung 2a!)

## Next-Wave Empirical Gap Checklist (Full Crates: Rung 1b / 2b / 3)

Measured directly via `/tmp/mblaze --check --lib` on full crate entry points:

| Crate / File | Exact Probe Hit | Next Feature Needed |
| --- | --- | --- |
| `crates/blaze-format-core/src/writer.rs:231` | `offset_of!(Header, len)` | Built-in `offset_of!(Type, field)` macro lowering to ISO C99 `offsetof(Type, field)` |
| `crates/blaze-format-core/src/leb.rs:144` | `[word[0], ..., ninth, tenth]` + `impl<A: Allocator> Bytes for blaze_own::Vec<u8, A>` | Bidirectional integer literal inference from array literal peers + cross-crate `blaze_own::Vec` |
| `crates/blaze-own/src/indexed_soa.rs:972` | `Type::<T>::method(...)` inside call args | Post-turbofish `::segment` continuation in expression paths |
| `crates/blaze-mem/src/chunks.rs:138` | Labeled block / loop `'label: { ... }` / `'label: loop { ... }` | Labeled loops & blocks (`'lbl: loop`/`while`/`for`/`{ ... }`, `break 'lbl`) |
| `crates/parser/src/grammar/attributes.rs:3` | `T![#]` bracket-delimited macro invocation from sibling `mod syntax_kind` | Load/expand `#[macro_export]` macros across sibling modules regardless of `mod` declaration order + `T![#]` punctuation matching |
| `crates/blaze-zir/src/body/by_name.rs:429` | Tuple/struct destructuring in `fn` parameters (`fn f((a, b): (u32, u32))`) | General pattern parameters in `fn` signatures |
| `crates/parser/src/line_break.rs:39` | `[b'\r', b'\n', ..]` on `&[u8]` slice | Slice pattern matching (`MB_PAT_ARRAY` on `MB_TY_SLICE` with `..` rest) |
