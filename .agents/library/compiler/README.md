# Compiler map

## Dual canonical projection

The [edition design](../../../docs/plan/design/edition.md#dual-canonical-projection) projects
one content-addressed semantic graph into a deterministic normalized `.rs` GitHub mirror
and a compact, lossless S-expression `.cdb` snapshot. Import must reproduce every semantic
`ItemId` bit for bit. The codec is a design target. Never persist a demand-local index as identity.

[ZIR](../../../crates/blaze-zir/src/body/desugar.rs) lowers `x |> f(a)` to `f(x, a)`.
Postfix `x.match { arms }` denotes `match x { arms }`. The
[formatter](../../../crates/blaze-fmt/src/matches.rs) has that spelling, with parser support
still to be established.

[`edition = "blaze-2026.11"`](../../../crates/edition/src/lib.rs) defaults to
`forbid(unsafe_code)` and denies production panics, `unwrap`, `expect`, unchecked indexing
and narrowing `as`. Name finite enum variants, order outputs and hashes deterministically,
and [bound wire allocations and recursion](../../../docs/plan/design/using-alloc-unification.md#safety-packs-14).

## Pure cores

Each crate root in the table declares `#![no_std]`, `#![forbid(unsafe_code)]` and
`#![blaze::sans_io]`. Keep host I/O in callers.

| Crate | Responsibility |
|---|---|
| [blaze-lazy-demand](../../../crates/blaze-lazy-demand/src/lib.rs) | Compute reachable modules and items and stream demanded work. |
| [blaze-lib-features](../../../crates/blaze-lib-features/src/lib.rs) | Collect library stability declarations under the selected configuration. |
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
