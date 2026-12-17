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
   `mblaze` with 2 or 3 C99 compilers, transpiles all verified ladder rungs (**82 targets**), verifies
   100% SHA-256 match and real-crate runtime harness execution, and prints `VERIFIED (SHA-256 match)`.

## Bottom-Up Crate Ladder

| Rung | Target | Status | Notes |
| --- | --- | --- | --- |
| **0** | `tools/mblaze/` Stage-0 + M2 + M3 + Wave D..K tests (**27 `.rs` tests**) | **VERIFIED** | 27/27 pass under `-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -Wsign-conversion -fsanitize=address,undefined` (verified on 8 MB Linux stack!) + DDC SHA-256 match; Tests 18, 20, 22, 23, 24, 25, 26 & 27 execute **37 complete unmodified real Blaze crates live**! |
| **1–3a leaves** | Real unmodified leaf modules across `blaze-mem`, `blaze-own`, `blaze-fixed`, `blaze-format-core`, `parser` (16 `.rs` files) | **VERIFIED** | 16/16 transpile via `--lib` to strict C99 `.o`; `harness_rung1.c` links & passes real `align.rs`, `racy.rs`, `disjoint_ranges.rs`, `xxhash.rs`, `parser/line_break.rs` |
| **1–3 full crates (Waves E–K!)** | **39 COMPLETE unmodified real Blaze crates (+ `blaze_sys` PAL = 40 total; 29/72 = 40.3% of the Wave K `blaze-bootstrap` graph!)**: Waves E–J (29 crates) + Wave K (+10 crates): **`blaze-machine`**, **`blaze-regex`**, **`blaze-reclaim`**, **`blaze-trace`**, **`blaze-roots`**, **`blaze-meter`**, **`blaze-text` (55.7K C99 lines + compile-time 128-bit Ryu `POW5`/`POW5_INV` tables!)**, **`blaze-units`**, **`blaze-tar` (66.6K C99 lines!)**, **`blaze-cond` (77.0K C99 lines BDD/cfg solver!)** | **39/39 FULL `.o` + 37 LIVE RUN** | All 39 compile unmodified via `mblaze --workspace` / `--lib` to strict ISO C99 `.o` with 0 warnings and **0 duplicate `--extern` / `mb_lib_keep_*` linker symbols**; Tests 18, 20, 22–27 execute **37 complete real crates live under ASan+UBSan**! |
| **1b–3 next crates (Wave L)** | `blaze-mem`, `blaze-swiss`, `blaze-hash`, `blaze-ids`, `blaze-format-core`, `blaze-pins`, `blaze-kit`, `blaze-columns`, `blaze-toml`, `parser` | **29 / 72 AT WAVE K (40.3%)** | See exact empirical Top 5 Wave L blocker histogram below |
| **4** | `crates/blaze-ty` | PLANNED | Type checking & trait solver |
| **5** | `crates/blaze-typeck` + `crates/blaze-build` + `crates/blaze-emit` | PLANNED | AIR lowering & codegen |
| **6** | `crates/blaze-cas` + lean `blaze-cli` (`blaze-min`) | PLANNED | Exclude `prove`/`repl`/`mcp`/`codemod`/`deploy`; **freeze `mblaze` here** |
| **7** | Stage-2 == Stage-3 fixpoint + 3-family DDC + `verify_chain` | **LIVE (82 TARGETS)** | `tools/mblaze/src/verify_chain.c` verified across 27 tests + 16 leaf `.o` + 39 full real crates |

## Verified Full Unmodified Real Blaze Crates (39/39 `.o` + `blaze_sys` PAL = 40 Total, 37 Live ASan+UBSan Execution)

All 39 complete crates below compile directly from unmodified `crates/*/src/lib.rs` with zero edits
to `crates/`, emit strict `-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion`-clean C99
`.o` files (with zero duplicate `--extern` or `mb_lib_keep_*` linker symbols), and match
byte-for-byte SHA-256 in `verify_chain`:

1. **`crates/blaze-fixed/src/lib.rs`** — all 4 modules (`lib.rs`, `brand.rs`, `fixed_vec.rs`, `planted.rs`)
2. **`crates/edition/src/lib.rs`** — live-tested `Edition::from_str("2024")`, `BlazeEdition::of_manifest("blaze-2027")`, `PackageEdition::BLAZE_DEFAULT` (`const fn` method evaluated via wired `const_eval.c`!), `Extensions`
3. **`crates/blaze-unicode/src/lib.rs`** (5 modules: `lib`, `grapheme`, `nfd`, `tables`, `width`) — live-tested `is_xid_start`, `is_xid_continue`, `is_emoji`, `width::str_width("hello世界") == 9`, `nfd::eq_canonical("e\u{0301}", "\u{00e9}") == true`
4. **`crates/blaze-phf/src/lib.rs`** — live-tested `slots(10) == 32`, `buckets(10) == 3`, 128-bit `fold`/`name_hash`/`hash`, `split_first_chunk::<8>`, `Phf<const SLOTS, const BUCKETS, const BY_NAME>`
5. **`crates/blaze-int/src/lib.rs`** — live-tested 128-bit `Cast::<u64, u16>::narrow(42)`, `Cast::<u64, u8>::narrow(300)` error, `Cast::<u64, u8>::saturate(999) == 255`, `Idx<const N>`
6. **`crates/rustc_lexer/src/lib.rs`** (`--extern blaze_unicode`) — live-tested `is_ident`, `strip_shebang`, `validate_raw_str`, and `Cursor::new(...).advance_token()` tokenizing real Rust!
7. **`crates/blaze-rng/src/lib.rs`** (Wave F) — live-tested canonical Steele-Lea-Flood `SplitMix64::new(0)` outputs (`0xe220a8397b1dcdaf`, `0x6e789e6aa1b965f4`), `fill` (`chunks_exact_mut` + `into_remainder`), and `shuffle` (`(1..n).rev()` + `swap`)!
8. **`crates/blaze-leb128/src/lib.rs`** (Wave F) — live-tested unrolled SWAR `encode_u64`/`decode_u64`/`put_u64`/`padded_u32` (DWARF `624485 -> 0xE5 0x8E 0x26`, `u64::MAX` 10-byte round-trip, 5-byte padded wasm relocation encoding, ISO C99 sret `[u8; 10]`/`[u8; 5]` returns)!
9. **`crates/blaze-memchr/src/lib.rs`** (`--extern blaze_int`, Wave F) — live-tested portable SWAR `ByteChunk`/`ByteMask`, `memchr`, `memchr2`, `memrchr`, `memmem::find`, and `memmem::Finder::new(b"world").find(...)` (with `FnMut` mutable-pointer closure capture)!
10. **`crates/blaze-sha256/src/lib.rs`** (Wave F) — live-tested FIPS 180-4 SHA-256 portable compression against all 3 NIST vectors (empty, `"abc"`, and multi-chunk 56-byte two-block streaming `Sha256::new().update().update().finish()`)!
11. **`crates/blaze-bitflags/src/lib.rs`** (Wave F) — live-tested `Flags` trait + generic `blaze_bitflags::iter::IterNames::<Perm>::new(&rw).remaining()` with associated type projection `F::Bits`!
12. **`crates/blaze-blake3/src/lib.rs`** (`--extern blaze_int`, Wave G) — full 8-file crate including portable ISO C99 `core::simd::Simd<u32, 2/4/8/16>`, `const_eval` `MESSAGE` table, `Rows`/`Lanes`/`Tree`/`Hasher`/`OutputReader`; live-tested official BLAKE3 vectors (`""`, `"abc"`) + 2,500-byte multi-chunk streaming `Hasher`!
13. **`crates/blaze-sha1/src/lib.rs`** (Wave G) — live-tested FIPS 180-4 SHA-1 (`""`, `"abc"`) + RFC 2202 HMAC-SHA-1!
14. **`crates/blaze-sfi-verify/src/lib.rs`** (Wave G) — full 2,183-LOC Lean-4-verified AArch64 SFI Binary Verifier; live-tested accepting safe `ADD+RET` and rejecting `SVC #0`!
15. **`crates/blaze-text-size/src/lib.rs`** (Wave G) — live-tested `TextSize`/`TextRange` arithmetic and `&str[TextRange]` indexing!
16. **`crates/blaze-sniff/src/lib.rs`** (Wave G) — live-tested PNG magic header dimension extraction (`640x480`) and Rust source sniffing!
17. **`crates/blaze-query/src/lib.rs`** (Wave G) — full crate strict ISO C99 `.o`!
18. **`crates/blaze-own/src/lib.rs`** (`--extern blaze_fixed, blaze_int, blaze_memchr`, Wave H — **Foundation Spine!**) — ALL **55 files / 56,623 LOC / 205 `using` clauses** compiled cleanly to strict ISO C99 `.o` (45,680 C99 lines); live-tested `xxh64(b"", 0) == 0xef46db3751d8e999`, `HostPath::from_text` (`is_rooted`, `file_name`, `extension`), and `Pow2Array<u32, 4>::get_masked` under ASan+UBSan!
19. **`crates/blaze-hex/src/lib.rs`** (Wave H) — full crate strict ISO C99 `.o` (46,952 C99 lines); live-tested `encode_into`, `encode_u32`, `nibble` under ASan+UBSan!
20. **`crates/blaze-base64/src/lib.rs`** (Wave H) — full crate strict ISO C99 `.o` (46,907 C99 lines) with `const_eval` `Alphabet::new(b"...")` & `Engine::new(&STANDARD_TABLE, ...)`; live-tested RFC 4648 `STANDARD` encode/decode round-trip + `URL_SAFE_NO_PAD` under ASan+UBSan!
21. **`crates/blaze-zstd/src/lib.rs`** (Wave H) — full RFC 8878 Zstandard encoder/decoder/FSE/Huffman/LZ77 strict ISO C99 `.o` (53,275 C99 lines); live-tested `frame_content_size` on a real RFC 8878 frame under ASan+UBSan!
22. **`crates/blaze-deflate/src/lib.rs`** (Wave I) — full RFC 1950 zlib + RFC 1951 DEFLATE + RFC 1952 gzip strict ISO C99 `.o` (50,939 C99 lines) with comptime slicing-by-8 `crc_tables()`; live-tested official RFC 1950 Adler-32 (`0x11e60398`) & RFC 1952 ISO-HDLC CRC-32 (`0xcbf43926`) both one-shot and streaming under ASan+UBSan!
23. **`crates/blaze-glob/src/lib.rs`** (Wave I) — full crate strict ISO C99 `.o` (47,760 C99 lines) with POSIX character classes (`[[:alpha:]]`), `char` ranges, `Iter::find -> Option<&T>`, and `str::rfind`/`trim_end_matches` fn-pointer matchers; live-tested `PathPattern::new(...).matches(...)` under ASan+UBSan!
24. **`crates/blaze-radix/src/lib.rs`** (Wave I) — full crate strict ISO C99 `.o` (618 C99 lines) with `OnceLock`, `&dyn Workers`, `(0..jobs).for_each`, and const `&dyn Trait` (`Radix::SERIAL`); live-tested order-preserving `signed_32`/`signed_64`/`pack_32` and `Radix::SERIAL` under ASan+UBSan!
25. **`crates/blaze-paths/src/lib.rs`** (Wave J) — full 469-LOC crate with compile-time `ConstPath::new`/`join`/`as_str` folded via `const_eval.c` (`str::as_bytes`, `slice::split_at`, `str::from_utf8`, `Self` struct-lit resolution) + `str::rfind([char; N])`; live-tested `ROOT`, `checkout::PROFILE`, `home::STORE`, `ConstPath::join`/`parent`/`file_name` under ASan+UBSan!
26. **`crates/blaze-spin/src/lib.rs`** (Wave J) — full 220-LOC bounded spin-yield backoff crate over `blaze_sys_c99` (`Duration::new`/`saturating_sub`/comparisons, `hint::black_box`, `errno` C99 macro escaping); live-tested `SpinWait::new().spin()` 16-round backoff under ASan+UBSan!
27. **`crates/blaze-data/src/lib.rs`** (Wave J) — full 39,300+ C99-line structured data crate (`Value`, `Int`, JSON Pointer, JSONPath, `using alloc`, `?` `From<AllocFailure>` conversion, `Self::Variant`, `char::encode_utf8`, `mem::swap` on arrays, `i128` checked math & `try_from`/`cmp`, recursive enum unification); live-tested `Int`/`Value`/`Kind` under ASan+UBSan!
28. **`crates/blaze-semver/src/lib.rs`** (Wave J) — full SemVer 2.0 crate (`Version`, `VersionReq`, `Comparator`, `<str as Ord>::cmp` fn-ptr, `Ordering::then_with`, `Iter::all(u8::is_ascii_digit)`); live-tested `Limits::SHIPPED`, `Op`, `Part`, `Error` under ASan+UBSan!
29. **`crates/blaze-queue/src/lib.rs`** (Wave J) — full lock-free concurrent queue crate (`ArrayQueue` + `SegQueue`, `UnsafeCell::get`, `NonNull::slice_from_raw_parts`/`as_ref` on slices, `UnsafeCell::new([T; N])` array memcpy, monomorphized `Ordering::SeqCst`); live-tested `ArrayQueue::try_new_in` FIFO push/pop under ASan+UBSan!
30. **`crates/blaze-machine/src/lib.rs`** (Wave K) — full deterministic state-machine / Büchi / Myhill-Nerode / lease / durable transcript crate; live-tested `FixedVec` + `Done` under ASan+UBSan!
31. **`crates/blaze-regex/src/lib.rs`** (Wave K) — full linear-time Thompson NFA + PikeVM regex crate; live-tested `Match::as_str`/`len`/`is_empty` + `RegexLimits::SHIPPED` under ASan+UBSan!
32. **`crates/blaze-reclaim/src/lib.rs`** (Wave K) — full epoch-based memory reclamation crate (`core::iter::successors`, `MapIter` collect/fold, `Cell` interior mutability); live-tested `pinned`/`in_task`/`scans` under ASan+UBSan!
33. **`crates/blaze-trace/src/lib.rs`** (Wave K) — full zero-alloc ring-buffer tracing crate (`dyn Trait` vtables & coercion, `_` params, `_tlv_atexit`); live-tested `Level::INFO.as_str()`/`compiled` + `Kind::SPAN` under ASan+UBSan!
34. **`crates/blaze-roots/src/lib.rs`** (Wave K) — full workspace root/mount/glob/read-list crate (`RangeBounds::start_bound/end_bound`, `StrSplit::filter`, `Result::map` fn-ptr, `let mut x = None` match inference); live-tested `RelPath::new` + `Glob::matches` under ASan+UBSan!
35. **`crates/blaze-meter/src/lib.rs`** (Wave K) — full telemetry/syscall/wait-accounting crate (`FlattenIter`, `ZipValVal`/`EnumZipRefRefMut`/`EnumZipMutSlice`, `Reverse<T>`, `sort_unstable_by_key`, multi-arg primitive fn-ptr paths, `Option::or`, lexicographic tuple `<`); live-tested `Waited::charge`/`total` + `Call::ALL` under ASan+UBSan!
36. **`crates/blaze-text/src/lib.rs`** (Wave K) — full 55.7K C99-line zero-`core::fmt` text formatting & parsing crate including compile-time 128-bit Ryu `POW5` (326 entries) and `POW5_INV` (342 entries) static tables evaluated by `const_eval.c` (`&mut self` writeback, `u128`/`i128` checked unsigned add/sub & parse, `#[rustc_comptime]` body stubbing, `dyn Put` fat-pointer vtables); live-tested `Count` + `Writes::str`/`int`/`float` (Ryu) + `parse_int` under ASan+UBSan!
37. **`crates/blaze-units/src/lib.rs`** (Wave K) — full phantom-typed physical & telemetry units crate over `blaze-text::Show`; live-tested `Bytes::<Read>::checked_add` + `Length::<Plain>::nm` under ASan+UBSan!
38. **`crates/blaze-tar/src/lib.rs`** (Wave K) — full 66.6K C99-line zero-copy streaming TAR reader/writer crate (`iter::from_fn` `.any()`/`.all()`, `Iter::try_fold`, `CopiedIter::skip_while`, `MbUtf8Chunks` + `MbUtf8Chunk::valid`/`invalid`, trait-vs-trait and trait-vs-inherent method disambiguation `__t__<Trait>`); live-tested `Reader::new_in` + `Name::NONE` under ASan+UBSan!
39. **`crates/blaze-cond/src/lib.rs`** (Wave K) — full 77.0K C99-line BDD & `cfg(...)` boolean solver crate (`FilterIter::all`/`any`, multi-ref tuple pattern match ergonomics, `ManuallyDrop<T>` auto-deref, `slice::binary_search`, `#[derive(Default)]` `T::default()`, struct-lit field type inference through `?`, unit `()` generic value assignment); live-tested `Cond::TRUE`/`not`/`is_false` + `Var::new` + `Limits::SHIPPED` under ASan+UBSan!

## Verified Real Unmodified Blaze Leaf Modules (16/16 `.o`, 5-Module Runtime Harness)

- **Runtime-verified in `harness_rung1.c` (5 modules across 4 crates):**
  `crates/blaze-mem/src/align.rs`, `crates/blaze-mem/src/racy.rs`,
  `crates/blaze-own/src/disjoint_ranges.rs`, `crates/blaze-own/src/xxhash.rs` (RFC 8878 XXH64),
  `crates/parser/src/line_break.rs`.
- **Additional strict ISO C99 `.o`-verified modules (11 modules):**
  `crates/blaze-own/src/{error,found,plant,cow,macros,make,sorted_slice}.rs`,
  `crates/blaze-fixed/src/{brand,planted}.rs`,
  `crates/blaze-format-core/src/{placed,planted}.rs`.

## Historical Empirical Gap Checklist (Wave L Top 5 Blockers on Slimmed 72-Crate `blaze-bootstrap`)

Wave K landed **+10 complete unmodified real Blaze crates** (jumping from **29 -> 39 full `.o` + `blaze_sys` PAL = 40 total; 29/72 = 40.3% of the Wave K `blaze-bootstrap` graph**; **37 crates executing live under ASan+UBSan**; **82/82 DDC SHA-256 targets**), PLUS fixed both Linux 3-way Clang+GCC+Fil-C CI blockers (`mblaze_sys_pal.h` strict C99 `posix_madvise` guard + iterative `else if` chain flattening in `resolve.c` & `emit_c99.c` for Linux 8 MB ASan stack!). Empirical Top 5 blockers for Wave L:

| Crate(s) | Next Concrete Gap | Unlocks |
| --- | --- | --- |
| `blaze-swiss`, `blaze-hash`, `blaze-mem`, `blaze-lock` | Const generic args in struct field types (`Ctrl<SLOTS>`) + default const generic eval (`Space<const N = SEGMENTS>`) | **4 foundational crates -> unblocks `blaze-ids`, `blaze-id`, `parser`, `blaze-tokens` (~20 crates!)** |
| `blaze-format-core`, `blaze-format`, `blaze-manifest`, `blaze-pack`, `blaze-toolchain`, `blaze-unit-graph` | Extern `<T as Trait>::ASSOC_CONST` (`Slice::SCHEMA`, `Layout::VERDICT`) via `find_struct_in(rp.mod_id, rp.item_name)` | **6–9 core format & manifest crates at once!** |
| `blaze-pins`, `blaze-git-fetch` | `const_eval` `include_str!` / `count_archives(RUST_TXT)` + const-generic `decode_array` inference | **2 bootstrap leaf crates immediately!** |
| `blaze-ids`, `blaze-kit`, `blaze-columns`, `blaze-native` | Cross-crate trait re-exports (`Blake3`) + local `Cell<T>` shadowing prelude + `core::simd` mixed-width arithmetic | **4 mid-tier bootstrap crates!** |
| Multi-crate zero-scope linking (all 72 crates) | Prefix non-`#[no_mangle]` crate-local symbols with crate name in `emit_c99.c` (eliminates remaining 9 symbol collisions across `blaze-sha1`/`sha256`/`phf`/`blake3`/`leb128`) | **100% zero-`-D` direct multi-crate linking across all 72 crates!** |
