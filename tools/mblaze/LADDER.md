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
   `mblaze` with 2 C99 compilers (honestly reporting whether independent families or same-family
   cross-opt builds ran), transpiles all verified ladder rungs, verifies 100% SHA-256 match and
   real-crate runtime harness execution, and prints `VERIFIED (SHA-256 match)`.

## Bottom-Up Crate Ladder

| Rung | Target | Status | Notes |
| --- | --- | --- | --- |
| **0** | `tools/mblaze/` Stage-0 + M2 + M3 (13 `.rs` tests) | **VERIFIED** | 13/13 pass under `-std=c99 -O2 -Wall -Wextra -Werror -Wpedantic -Wconversion -fsanitize=address,undefined` + DDC SHA-256 match |
| **1a** | Real unmodified Blaze leaf modules (7 `.rs` files in `blaze-mem`, `blaze-own`, `blaze-fixed`) | **VERIFIED** | All 7 transpile with `--lib` to strict C99 `.o` (0 warnings, 0 UB, 0 leaks); `harness_rung1.c` links & passes real `align.rs`, `disjoint_ranges.rs`, and `xxhash.rs` (official RFC 8878 + streaming XXH64 vectors) |
| **1b** | Full `crates/blaze-own/src/lib.rs` (~48k LOC) + `crates/blaze-mem/src/lib.rs` (~25k LOC) | **NEXT** | Probed; concrete gap checklist below |
| **2** | `crates/blaze-format/src/lib.rs` | **PROBED** | Probed; concrete gap checklist below |
| **3** | `crates/parser/src/lib.rs` + `crates/blaze-zir/src/lib.rs` | **PROBED** | Probed; concrete gap checklist below |
| **4** | `crates/blaze-ty` | PLANNED | Type checking & trait solver |
| **5** | `crates/blaze-air` + `crates/blaze-emit` | PLANNED | AIR lowering & codegen |
| **6** | `crates/blaze-cas` + lean `blaze-cli` (`blaze-min`) | PLANNED | Exclude `prove`/`repl`/`mcp`/`codemod`/`deploy`; **freeze `mblaze` here** |
| **7** | Stage-2 == Stage-3 fixpoint + 2-family DDC + `verify_chain` | **TOOL READY** | `tools/mblaze/src/verify_chain.c` live on Rung 0 + Rung 1a (20 targets) |

## Verified Rung-1a Real Unmodified Blaze Leaf Modules

All 7 files below come read-only from `crates/` with zero edits, compile cleanly via `mblaze --lib`
to strict ISO C99 `.o` under ASan + UBSan, and match SHA-256 across `verify_chain`:

- `crates/blaze-mem/src/align.rs` — `align_up`, `checked_align_up`, `align_down`, `is_aligned`, `padding_for`, `align_range` (`usize`/`u32`/`u64` via `macro_rules! align_fns!`) — **runtime verified in `harness_rung1.c`**
- `crates/blaze-own/src/disjoint_ranges.rs` — `DisjointRanges` sorted disjoint range validation, closure `partition_point` binary search, `contains_point`, `overlaps` — **runtime verified in `harness_rung1.c`**
- `crates/blaze-own/src/xxhash.rs` — full 64-bit one-shot & streaming `Xxh64` hasher with unaligned loads & 32B stripe loop — **runtime verified against official RFC 8878 & XXH64 vectors (240+ streaming checks) in `harness_rung1.c`**
- `crates/blaze-own/src/found.rs` — `Found<T, E>` with `impl FnOnce` combinators & `Result<(), ()>`
- `crates/blaze-fixed/src/planted.rs` — `Planted` marker & helpers
- `crates/blaze-own/src/plant.rs` — `std::thread_local!` + inline `const { ... }`
- `crates/blaze-own/src/cow.rs` — `ToOwned` trait with associated type `type Owned: Borrow<Self>`

## Empirical Gap Checklist for Rung 1b & Rung 2 / 3

Measured directly via `/tmp/mblaze --check --lib` on full crate entry points:

| Crate / File | Exact Probe Hit | Next Feature Needed |
| --- | --- | --- |
| `crates/blaze-own/src/alloc_ref.rs:55` | `#[cfg(test)] use crate::plant::{self, Plant};` + `use crate::{..., brand::Arena};` | Attribute filtering on `use` items + nested multi-segment `use` trees (`{self, a::B}`) + `NonNull<[u8]>` DST fat pointers |
| `crates/blaze-mem/src/arena.rs:225` | `let mut run = [NONE; chunks::GIVE_RUN];` | Path-qualified const expressions as array literal repeat counts (`[val; mod::CONST]`) |
| `crates/blaze-mem/src/revision.rs:27` | `type Foo<T> = ...;` | Generic type aliases (`type Alias<T> = ...`) |
| `crates/blaze-own/src/error.rs:78` | `struct Local { ... }` inside `fn` body | Item declarations (`struct`/`enum`/`fn`) inside block scopes |
| `crates/blaze-format/src/lib.rs:51` | `record! { pub struct SpansRoot: 1 { ... } }` | Cross-crate dependency loader (`--extern crate=path`) + cross-crate `#[macro_export]` `macro_rules!` import |
| `crates/parser/src/cook.rs:221` | `'\u{20}'..='\u{7e}' => ...` | Unicode `\u{...}` escapes in lexer + inclusive range patterns (`a..=b`) |
| `crates/blaze-zir/src/body/asm.rs:27` | `use parser::SyntaxKind::{self, *};` | Mixed `self` + `*` glob inside `use` brace groups |
| *(crate graph)* | `blaze-own` nightly attrs (`allocator_api`, `min_specialization`, `unsize`), `blaze-sys` FFI | Minimal C99-backed `blaze-sys` / `blaze-memchr` leaf shims + crate dependency resolution (`--extern`) |
