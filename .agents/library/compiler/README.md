# Compiler map

## Dual canonical projection

[Design target](../../../docs/plan/design/edition.md#dual-canonical-projection) — one content-addressed semantic graph,
deterministic normalized GitHub `.rs` mirror, compact lossless S-expression `.cdb` snapshot.
Import must reproduce each semantic `ItemId` bit for bit. Never persist demand-local indices as identity.

## Edition and lowering

[`PackageEdition`](../../../crates/edition/src/lib.rs) specifies manifest policy. Verify support separately.

- Rust 2015–2024 retain their macro rules. From `edition = "blaze-2026.11"`, `denies_macros()` bans `macro_rules!` and procedural macros.
- `enables_comptime_type_fns()` covers struct and enum synthesis via `comptime fn(...) -> type`, `#[blaze::reflect]` and `inline for`. [Parser fixture](../../../crates/parser/src/tests/comptime.rs) spells the return type `Type`.
- Blaze defaults to `forbid(unsafe_code)`. Deny production panics, `unwrap`, `expect`, unchecked indexing and narrowing `as`. Name finite enum variants. Order outputs and hashes.

- [Parser](../../../crates/parser/src/grammar/expressions.rs) — `x |> match { ... }` and `x.match { ... }` both match on `x`.
- [Syntax](../../../crates/syntax/src/ast/expr_ext.rs) — Distinguishes both forms. Detects direct placeholder in `x |> f(a, _)` (intended `f(a, x)`).
- [ZIR](../../../crates/blaze-zir/src/body/desugar.rs) — Still prepends the input, as in `x |> f(a)` → `f(x, a)`.
- Formatter — [Rejects pipes](../../../crates/blaze-fmt/src/parse/lower/mod.rs). [Lowers matches as prefix](../../../crates/blaze-fmt/src/parse/lower/expr.rs) despite its [postfix printer](../../../crates/blaze-fmt/src/matches.rs).

## Storage and safety

[`bstd::cap::Vec<T>`](../../../crates/blaze-std/src/lib.rs) stores zero allocator bytes.
Supply `using alloc: Alloc<'_>` for growth. For allocator identity use
[`blaze_own::cap::BrandedVec<'id, T>`](../../../crates/blaze-own/src/cap.rs) inside `BrandedAlloc::scope`.

[Safety Packs 1–4](../../../docs/plan/design/using-alloc-unification.md#safety-packs-14)
live in [`bstd::safety`](../../../crates/blaze-std/src/safety.rs) unless qualified below.

- Check layout and numbers with `Align`, `FiniteF32` and `FiniteF64`. Convert absolute `FileOffset` positions to item-relative `RelSpan` for keys.
- Bound decoding with `Depth<MAX>`, `WireSlice::checked_reserve_count` and `CheckedLeb128`.
- Validate paths and links with `SafeRelPath` and `SafeUrl`. Replace files with [`bstd::fs::write_atomic`](../../../crates/blaze-std/src/fs.rs).
- [`bstd::secret`](../../../crates/blaze-std/src/secret.rs) defines `Secret<T>` and `SecretBytes<N>`. `bstd::safety::Secret<N>` names the latter.
- Use `ScopeGuard` for cleanup, `eintr_retry` for bounded retries (never `close`) and `KeyRuns` for adjacent equal keys.

## Pure cores

All roots in this table declare `#![no_std]`, `#![forbid(unsafe_code)]` and
`#![blaze::sans_io]`. Callers own host I/O.

| Crate | Responsibility |
|---|---|
| [blaze-lazy-demand](../../../crates/blaze-lazy-demand/src/lib.rs) | Reachable modules and items, streamed demand. |
| [blaze-lib-features](../../../crates/blaze-lib-features/src/lib.rs) | Library stability declarations for selected config. |
| [blaze-c](../../../crates/blaze-c/src/lib.rs) | C header imports. Former blaze-c-front in `blaze_c::front`. |
| [blaze-cond](../../../crates/blaze-cond/src/lib.rs) | Config predicates as reduced ordered decision diagrams. |
| [blaze-zir](../../../crates/blaze-zir/src/lib.rs) | File outlines and lazy bodies → untyped ZIR. |
| [blaze-air](../../../crates/blaze-air/src/lib.rs) | Portable types and checked AIR bodies. |
| [blaze-regex-dfa](../../../crates/blaze-regex-dfa/src/lib.rs) | Compile regex arms and prove exhaustiveness and shadowing. |
| [blaze-hashcons](../../../crates/blaze-hashcons/src/lib.rs) | Intern values by domain-separated content identity. |
| [blaze-record](../../../crates/blaze-record/src/lib.rs) | Encode result keys, read lists and answers. |
| [blaze-bpg2](../../../crates/blaze-bpg2/src/lib.rs) | Branch entropy and value histograms for specialization. |
| [blaze-portable-pgo](../../../crates/blaze-portable-pgo/src/lib.rs) | Merge content-keyed `.blzpgo` profiles across runs. |
| [blaze-whole-opt](../../../crates/blaze-whole-opt/src/lib.rs) | Whole-program layout, register ABI and specialization. |
| [blaze-exttsp](../../../crates/blaze-exttsp/src/lib.rs) | Cluster code by execution density and byte distance. |
| [blaze-cfg-layout](../../../crates/blaze-cfg-layout/src/lib.rs) | Control flow and block order for LIR selectors. |
| [blaze-ra](../../../crates/blaze-ra/src/lib.rs) | Verify AArch64 machine SSA and allocate registers. |
| [blaze-abi](../../../crates/blaze-abi/src/lib.rs) | Calling conventions and argument placement for LIR selectors. |
| [blaze-enc-a64](../../../crates/blaze-enc-a64/src/lib.rs) | Encode AArch64 instruction words and standalone kernels. |
| [blaze-enc-x64](../../../crates/blaze-enc-x64/src/lib.rs) | Encode x86-64 instructions into caller buffers. |
| [blaze-code](../../../crates/blaze-code/src/lib.rs) | Leaf code, data and exception-handling records. |
| [blaze-coff](../../../crates/blaze-coff/src/lib.rs) | Verify and relocate AMD64 and ARM64 COFF objects and read Windows `.lib` archives. |
| [blaze-apple-sdk](../../../crates/blaze-apple-sdk/src/lib.rs) | macOS SDK identity and location. |
| [blaze-tbd](../../../crates/blaze-tbd/src/lib.rs) | Extract install names from macOS SDK text stubs. |
| [blaze-unwind](../../../crates/blaze-unwind/src/lib.rs) | Write Mach-O `__unwind_info` and ELF `.eh_frame_hdr` from neutral rows. |
| [blaze-diag-parse](../../../crates/blaze-diag-parse/src/lib.rs) | Classify diagnostic lines and parse inline Markdown. |
| [blaze-ecs-explorer](../../../crates/blaze-ecs-explorer/src/lib.rs) | ECS snapshots → HTTP, JSON and TAB responses, WebGPU scene buffers. |

The [blaze-lint-defs](../../../crates/blaze-lint-defs/src/lib.rs) lint registry also declares
`#![no_std]` and `#![forbid(unsafe_code)]`.
