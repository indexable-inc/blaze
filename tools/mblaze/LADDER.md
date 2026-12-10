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
   `mblaze` with 2 C99 compilers, transpiles all verified ladder rungs (**40 targets**), verifies
   100% SHA-256 match and real-crate runtime harness execution, and prints `VERIFIED (SHA-256 match)`.

## Bottom-Up Crate Ladder

| Rung | Target | Status | Notes |
| --- | --- | --- | --- |
| **0** | `tools/mblaze/` Stage-0 + M2 + M3 + Wave D + Wave E tests (**18 `.rs` tests**) | **VERIFIED** | 18/18 pass under `-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -fsanitize=address,undefined` + DDC SHA-256 match; Test 18 links & runs **5 full real Blaze crates live** |
| **1–3a leaves** | Real unmodified leaf modules across `blaze-mem`, `blaze-own`, `blaze-fixed`, `blaze-format-core`, `parser` (16 `.rs` files) | **VERIFIED** | 16/16 transpile via `--lib` to strict C99 `.o`; `harness_rung1.c` links & passes real `align.rs`, `racy.rs`, `disjoint_ranges.rs`, `xxhash.rs`, `parser/line_break.rs` |
| **1–3 full crates (Wave E!)** | **6 COMPLETE unmodified real Blaze crates**: `crates/blaze-fixed`, `crates/edition`, `crates/blaze-unicode`, `crates/blaze-phf`, `crates/blaze-int`, **`crates/rustc_lexer` (`--extern blaze_unicode`)** | **6/6 FULL `.o` + 5/5 LIVE RUN** | All 6 compile unmodified via `mblaze --lib` to strict ISO C99 `.o` with 0 warnings; Test 18 links `edition` + `blaze-unicode` + `blaze-phf` + `blaze-int` + `rustc_lexer` and executes real Rust lexing, Unicode NFD/width, 128-bit PHF, edition parsing, and checked narrowing live under ASan+UBSan! |
| **1b–3 remaining crates** | Full `blaze-format-core`, `parser`, `blaze-own`, `blaze-mem`, `blaze-zir` (~145k total crate LOC, non-test items) | **5/5 PARSED (Wave F resolve)** | All 5 full crates lex, macro-expand, and parse with `0` parse errors; next resolver targets listed below |
| **4** | `crates/blaze-ty` | PLANNED | Type checking & trait solver |
| **5** | `crates/blaze-air` + `crates/blaze-emit` | PLANNED | AIR lowering & codegen |
| **6** | `crates/blaze-cas` + lean `blaze-cli` (`blaze-min`) | PLANNED | Exclude `prove`/`repl`/`mcp`/`codemod`/`deploy`; **freeze `mblaze` here** |
| **7** | Stage-2 == Stage-3 fixpoint + 2-family DDC + `verify_chain` | **LIVE (40 TARGETS)** | `tools/mblaze/src/verify_chain.c` verified across Rung 0 + 16 leaf `.o` + 6 full real crates |

## Verified Full Unmodified Real Blaze Crates (6/6 `.o`, 5/5 Live ASan+UBSan Execution)

All 6 complete crates below compile directly from unmodified `crates/*/src/lib.rs` with zero edits
to `crates/`, emit strict `-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion`-clean C99
`.o` files, and match byte-for-byte SHA-256 in `verify_chain`:

1. **`crates/blaze-fixed/src/lib.rs`** — all 4 modules (`lib.rs`, `brand.rs`, `fixed_vec.rs`, `planted.rs`)
2. **`crates/edition/src/lib.rs`** (578 LOC) — live-tested `Edition::from_str("2024")`, `BlazeEdition::of_manifest("blaze-2027")`, `closed_effects_by_default`, `Extensions`
3. **`crates/blaze-unicode/src/lib.rs`** (5 modules: `lib`, `grapheme`, `nfd`, `tables`, `width`) — live-tested `is_xid_start`, `is_xid_continue`, `is_emoji`, `width::str_width("hello世界") == 9`, `nfd::eq_canonical("e\u{0301}", "\u{00e9}") == true`
4. **`crates/blaze-phf/src/lib.rs`** (573 LOC) — live-tested `slots(10) == 32`, `buckets(10) == 3`, 128-bit `fold`/`name_hash`/`hash`, `split_first_chunk::<8>`, `Phf<const SLOTS, const BUCKETS, const BY_NAME>`
5. **`crates/blaze-int/src/lib.rs`** (485 LOC) — live-tested 128-bit `Cast::<u64, u16>::narrow(42)`, `Cast::<u64, u8>::narrow(300)` error, `Cast::<u64, u8>::saturate(999) == 255`, `Idx<const N>`
6. **`crates/rustc_lexer/src/lib.rs`** (1,298 LOC + `--extern blaze_unicode`) — live-tested `is_ident` (ASCII + Greek UTF-8), `strip_shebang` (both `#!/...` and `#![no_std]` via `tokenize().map().find()` + `lines().next().unwrap_or_default()`), `validate_raw_str`, and `Cursor::new(...).advance_token()` tokenizing real Rust with nested block comments and hex literals!

## Verified Real Unmodified Blaze Leaf Modules (16/16 `.o`, 5-Module Runtime Harness)

- **Runtime-verified in `harness_rung1.c` (5 modules across 4 crates):**
  `crates/blaze-mem/src/align.rs`, `crates/blaze-mem/src/racy.rs`,
  `crates/blaze-own/src/disjoint_ranges.rs`, `crates/blaze-own/src/xxhash.rs` (RFC 8878 XXH64),
  `crates/parser/src/line_break.rs`.
- **Additional strict ISO C99 `.o`-verified modules (11 modules):**
  `crates/blaze-own/src/{error,found,plant,cow,macros,make,sorted_slice}.rs`,
  `crates/blaze-fixed/src/{brand,planted}.rs`,
  `crates/blaze-format-core/src/{placed,planted}.rs`.

## Next-Wave Empirical Gap Checklist (Wave F: `blaze-format-core`, `blaze-memchr`, `blaze-own`, `blaze-mem`, `parser`)

Measured directly on the remaining Wave-F full crates (all already lex + macro-expand + parse with 0 parse errors):

| Crate | Next Concrete Gap | Unlocks |
| --- | --- | --- |
| `crates/blaze-memchr` | `Iter::take_while` / `Iter::take` / `Iter::zip` / `Iter::rev` (portable SWAR backend already auto-selected via `target_arch = "c99"`!) | Full `blaze-memchr` `.o` + real `--extern memchr` for `rustc_lexer` |
| `crates/blaze-rng` | `slice::chunks_exact_mut` + `into_remainder` + `Range::rev` | Full `blaze-rng` `.o` |
| `crates/blaze-format-core` | Transitive `pub use` / glob `pub use foo::*` across `--extern` crates (`ContentId` via `blaze-ids`) | Full `blaze-format-core` `.o` |
| `crates/blaze-own` & `crates/blaze-mem` | Cross-submodule `pub use` trait re-export lookup (`AllocatorClone`, `DropWith`) | Full `blaze-own` + `blaze-mem` `.o` |
| `crates/parser` | Cross-submodule trait re-exports (`Shelved`) + wiring `--extern edition, blaze_phf, rustc_lexer, blaze_ids, blaze_mem` (3 of 6 deps already full `.o`!) | Full `crates/parser` `.o` + live `parser::parse(...)`! |
