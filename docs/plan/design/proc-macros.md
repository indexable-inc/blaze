---
status: plan
summary: How blaze runs proc macros and pure-Rust build scripts (compiled by blaze itself to native host modules with zero-`unsafe` safe-Rust instrumented `std` via `blaze-comptime-sys`, plus an explicit `unsafe` allowlist and OS confinement or micro-VM for native tools and C-linking build scripts), and how it keys and keeps the expansions.
date: 2026-11-01
---
# Proc macros

The **calling crate** selects the macro policy. Rust 2015–2024 crates, including
crates.io dependencies, retain Rust macros. From [`blaze-2026.11`](edition.md)
onward, [`BlazeEdition::denies_macros()`](../../../packages/edition/src/lib.rs) applies.
Use [typed generation](comptime.md) with `#[blaze::reflect]`, `inline for` and
`comptime fn(...) -> Type`.

- `blaze::no_macros_in_blaze_edition` flags `macro_rules!` and proc-macro definitions.
  `blaze::blaze_edition_proc_macro` flags direct `proc_macro` imports and paths.
- [`ProcCx` in blaze-proc-macro](../../../crates/blaze-proc-macro/src/hook.rs)
  forwards the inner [`ExpandCx::blaze_edition()`](../../../crates/blaze-expand/src/cx.rs).
  The default `None` selects Rust compatibility.
- With a Blaze edition, [blaze-expand](../../../crates/blaze-expand/src/expand.rs) rejects `macro_rules!`,
  `macro` and user proc macros before preparation or dispatch, including calls
  to previously prepared definitions. Built-in functions, attributes and derives
  remain available. Expansion also rejects declarative macro definitions introduced
  by output such as `include!`.

## Confinement

The confinement target for external proc macros is Tier 1
software fault isolation (SFI) for pure Rust and Tier 2 hypervisor isolation
(`hvbox` on macOS) for native tools, unsafe code and FFI.

Today the [module safety marker](../../../crates/blaze-proc-macro/src/module.rs)
selects the execution path. The [host](../../../crates/blaze-proc-macro/src/host.rs)
runs `verified-safe` modules in process under explicit grants. It rejects
`sfi-verified` modules because the SFI executor is unavailable. Other modules run in
an OS-confined worker (Seatbelt on macOS, Landlock and seccomp on Linux).
Native tools and C-linking build scripts also require confinement. The hypervisor
route requires owner permission ([end-state](end-state.md) D175 and D177).

[`blaze-cli`](../../../crates/blaze-cli/src/native_module_compile.rs) compiles macro
and build-script crates to native host modules. It enables `blaze-proc-macro/runtime`
for the host, [sans-IO bridge](../../../crates/blaze-proc-macro/src/server.rs) and
build scripts. Callers that only look up modules and cached expansions can omit
the runtime. Module load failures identify the crate.

## Keys

Each [expansion record](../../../crates/blaze-proc-macro/src/record.rs) maps
a base key and a read list to an answer.

- The base key covers the module digest, macro index, name and kind, edition,
  and the kind, spacing and text of input and attribute tokens.
- The [read list](../../../crates/blaze-expand/src/expansion.rs) stores entries and
  text in guarded `blaze_own::cap::Vec` buffers with zero bytes of allocator state
  in each vector. Lookup replays each `env:NAME`, `file:path`, `dir:path` or `stat:path`
  query against the package. A changed answer invalidates the expansion.
- The answer encodes the expansion in canonical bytes independent of checkout
  location. Conflicting answers for identical reads and digests are refused (rule 21).

## Comptime patches

Callers select built-in replacements for supported Rust macros with
`ProcMacrosOpts::comptime_patch` (`ComptimePatch::On` or `Off`). If a macro needs
a compiled module and none is available, `Finding::MissingModule` names the crate.

