# Compiler map

## Dual canonical projection

The [edition design](../../../docs/plan/design/edition.md#dual-canonical-projection) projects
one content-addressed semantic graph into a deterministic normalized `.rs` GitHub mirror
and a compact, lossless S-expression `.cdb` snapshot. Import must reproduce every semantic
`ItemId` bit for bit. The codec is a design target. Never persist a demand-local index as identity.

## Edition and lowering

Use [`PackageEdition`](../../../crates/edition/src/lib.rs) for manifest policy. From
`edition = "blaze-2026.11"`, `denies_macros()` specifies a ban on `macro_rules!` and
procedural macros. `enables_comptime_type_fns()` specifies struct and enum synthesis
with `comptime fn(...) -> type`, `#[blaze::reflect]` and `inline for`. The
[parser fixture](../../../crates/parser/src/tests/comptime.rs) spells the return type
`Type`. Neither policy query proves end-to-end support. Rust 2015–2024 keep their macro rules.
Blaze defaults to `forbid(unsafe_code)` and denies production panics, `unwrap`, `expect`,
unchecked indexing and narrowing `as`. Name finite enum variants and order outputs and hashes.

The [parser](../../../crates/parser/src/grammar/expressions.rs) accepts both
`x |> match { ... }` and `x.match { ... }` with `x` as the scrutinee.
[Syntax](../../../crates/syntax/src/ast/expr_ext.rs) distinguishes these forms and detects
the direct placeholder in `x |> f(a, _)` (intended `f(a, x)`).
[ZIR](../../../crates/blaze-zir/src/body/desugar.rs) still prepends the input as in
`x |> f(a)` → `f(x, a)`. The formatter [rejects pipes](../../../crates/blaze-fmt/src/parse/lower/mod.rs)
and [lowers matches as prefix](../../../crates/blaze-fmt/src/parse/lower/expr.rs) despite
its [postfix printer](../../../crates/blaze-fmt/src/matches.rs).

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

Each crate root in the table declares `#![no_std]`, `#![forbid(unsafe_code)]` and
`#![blaze::sans_io]`. Keep host I/O in callers.

| Crate | Responsibility |
|---|---|
| [blaze-lazy-demand](../../../crates/blaze-lazy-demand/src/lib.rs) | Compute reachable modules and items and stream demanded work. |
| [blaze-lib-features](../../../crates/blaze-lib-features/src/lib.rs) | Collect library stability declarations under the selected configuration. |
| [blaze-c](../../../crates/blaze-c/src/lib.rs) | Import C headers. The former blaze-c-front now lives in `blaze_c::front`. |
| [blaze-cond](../../../crates/blaze-cond/src/lib.rs) | Represent configuration predicates as reduced ordered decision diagrams. |
| [blaze-zir](../../../crates/blaze-zir/src/lib.rs) | Lower file outlines and lazy bodies to untyped ZIR. |
| [blaze-air](../../../crates/blaze-air/src/lib.rs) | Define portable types and checked AIR bodies. |
| [blaze-regex-dfa](../../../crates/blaze-regex-dfa/src/lib.rs) | Compile regex arms and prove exhaustiveness and shadowing. |
| [blaze-hashcons](../../../crates/blaze-hashcons/src/lib.rs) | Intern values by domain-separated content identity. |
| [blaze-record](../../../crates/blaze-record/src/lib.rs) | Encode result keys, read lists and answers. |
| [blaze-bpg2](../../../crates/blaze-bpg2/src/lib.rs) | Record branch entropy and value histograms for specialization. |
| [blaze-portable-pgo](../../../crates/blaze-portable-pgo/src/lib.rs) | Merge content-keyed `.blzpgo` profiles across runs. |
| [blaze-whole-opt](../../../crates/blaze-whole-opt/src/lib.rs) | Plan whole-program layout, register ABI and specialization. |
| [blaze-exttsp](../../../crates/blaze-exttsp/src/lib.rs) | Cluster code by execution density and byte distance. |
| [blaze-cfg-layout](../../../crates/blaze-cfg-layout/src/lib.rs) | Analyze control flow and order basic blocks for the LIR selectors. |
| [blaze-ra](../../../crates/blaze-ra/src/lib.rs) | Verify AArch64 machine SSA and allocate registers. |
| [blaze-abi](../../../crates/blaze-abi/src/lib.rs) | Plan calling conventions and argument placement for LIR selectors. |
| [blaze-enc-a64](../../../crates/blaze-enc-a64/src/lib.rs) | Encode AArch64 instruction words and standalone kernels. |
| [blaze-enc-x64](../../../crates/blaze-enc-x64/src/lib.rs) | Encode x86-64 instructions into caller buffers. |
| [blaze-code](../../../crates/blaze-code/src/lib.rs) | Define leaf code, data and exception-handling records. |
| [blaze-coff](../../../crates/blaze-coff/src/lib.rs) | Verify and relocate AMD64 and ARM64 COFF objects and read Windows `.lib` archives. |
| [blaze-apple-sdk](../../../crates/blaze-apple-sdk/src/lib.rs) | Identify the macOS SDK and its location. |
| [blaze-tbd](../../../crates/blaze-tbd/src/lib.rs) | Extract install names from macOS SDK text stubs. |
| [blaze-unwind](../../../crates/blaze-unwind/src/lib.rs) | Write Mach-O `__unwind_info` and ELF `.eh_frame_hdr` from neutral rows. |
| [blaze-diag-parse](../../../crates/blaze-diag-parse/src/lib.rs) | Classify diagnostic lines and parse inline Markdown. |
| [blaze-ecs-explorer](../../../crates/blaze-ecs-explorer/src/lib.rs) | Produce HTTP, JSON and TAB responses and WebGPU scene buffers for ECS snapshots. |

The [blaze-lint-defs](../../../crates/blaze-lint-defs/src/lib.rs) lint registry also declares
`#![no_std]` and `#![forbid(unsafe_code)]`.
