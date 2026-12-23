# Compiler map

## Dual canonical projection

[Design target](../../../docs/plan/design/edition.md#dual-canonical-projection) — one content-addressed semantic graph,
deterministic normalized GitHub `.rs` mirror, compact lossless S-expression `.cdb` snapshot.
Import must reproduce each semantic `ItemId` bit for bit. Never persist demand-local indices as identity.

## Edition and lowering

[`PackageEdition`](../../../packages/edition/src/lib.rs) specifies manifest policy. Verify support separately.

- Rust 2015–2024 retain their macro rules. From `edition = "blaze-2026.11"`, `denies_macros()` bans `macro_rules!` and procedural macros.
- `enables_comptime_type_fns()` covers struct and enum synthesis via `comptime fn(...) -> type`, `#[blaze::reflect]` and `inline for`. [Parser fixture](../../../packages/parser/src/tests/comptime.rs) spells the return type `Type`.
- Blaze defaults to `forbid(unsafe_code)`. Deny production panics, `unwrap`, `expect`, unchecked indexing and narrowing `as`. Name finite enum variants. Order outputs and hashes.

- [Parser](../../../packages/parser/src/grammar/expressions.rs) — `x |> match { ... }` and `x.match { ... }` both match on `x`.
- [Syntax](../../../packages/syntax/src/ast/expr_ext.rs) — Distinguishes both forms. Detects direct placeholder in `x |> f(a, _)` (intended `f(a, x)`).
- Formatter — [Rejects pipes](../../../packages/fmt/src/parse/lower/mod.rs). [Lowers matches as prefix](../../../packages/fmt/src/parse/lower/expr.rs) despite its [postfix printer](../../../packages/fmt/src/matches.rs).

## Storage and safety

[`bstd::cap::Vec<T>`](../../../packages/bstd/src/lib.rs) stores zero allocator bytes.
Supply `using alloc: Alloc<'_>` for growth. For allocator identity use
[`blaze_own::cap::BrandedVec<'id, T>`](../../../packages/own/src/cap.rs) inside `BrandedAlloc::scope`.

[Safety Packs 1–4](../../../docs/plan/design/using-alloc-unification.md#safety-packs-14)
live in [`bstd::safety`](../../../packages/bstd/src/safety.rs) unless qualified below.

- Check layout and numbers with `Align`, `FiniteF32` and `FiniteF64`. Convert absolute `FileOffset` positions to item-relative `RelSpan` for keys.
- Bound decoding with `Depth<MAX>`, `WireSlice::checked_reserve_count` and `CheckedLeb128`.
- Validate paths and links with `SafeRelPath` and `SafeUrl`. Replace files with [`bstd::fs::write_atomic`](../../../packages/bstd/src/fs.rs).
- [`bstd::secret`](../../../packages/bstd/src/secret.rs) defines `Secret<T>` and `SecretBytes<N>`. `bstd::safety::Secret<N>` names the latter.
- Use `ScopeGuard` for cleanup, `eintr_retry` for bounded retries (never `close`) and `KeyRuns` for adjacent equal keys.

## Pure cores

All roots in this table declare `#![no_std]`, `#![forbid(unsafe_code)]` and
`#![blaze::sans_io]`. Callers own host I/O.

| Crate | Responsibility |
|---|---|
| [blaze-c](../../../packages/c/src/lib.rs) | C header imports. Former blaze-c-front in `blaze_c::front`. |
| [blaze-cond](../../../packages/cond/src/lib.rs) | Config predicates as reduced ordered decision diagrams. |
| [blaze-hashcons](../../../packages/hashcons/src/lib.rs) | Intern values by domain-separated content identity. |
| [blaze-portable-pgo](../../../packages/portable-pgo/src/lib.rs) | Merge content-keyed `.blzpgo` profiles across runs. |
| [blaze-diag-parse](../../../packages/diag-parse/src/lib.rs) | Classify diagnostic lines and parse inline Markdown. |
| [blaze-ecs-explorer](../../../packages/ecs-explorer/src/lib.rs) | ECS snapshots → HTTP, JSON and TAB responses, WebGPU scene buffers. |

`#![no_std]` and `#![forbid(unsafe_code)]`.
