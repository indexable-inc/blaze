---
status: plan
summary: How blaze runs proc macros and pure-Rust build scripts (compiled by blaze itself to native host modules with zero-`unsafe` safe-Rust instrumented `std` via `blaze-comptime-sys`, plus an explicit `unsafe` allowlist and OS confinement or micro-VM for native tools and C-linking build scripts), and how it keys and keeps the expansions.
date: 2026-11-01
---
# Proc macros

This compatibility path serves Rust 2015–2024 crates, including crates.io dependencies.
The [Blaze edition](edition.md) bans `macro_rules!` and procedural macros from
`blaze-2026.11` onward. Use [typed generation](comptime.md) instead.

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

Part of [usercode](../../plan.md). Code:

- `crates/blaze-expand/`: macro calls and their expansion records, item-relative.
- `crates/blaze-cli/src/native_module_compile.rs`: a macro or build-script crate compiled to a
  native host module, through `crates/blaze-export/src/native_dylib.rs` and
  `crates/blaze-export/src/native_so.rs`.
- `crates/blaze-proc-macro/src/host.rs` and `crates/blaze-proc-macro/src/server.rs`:
  the in-process native proc-macro host (`dlopen`/`dlsym` over `BlazePmHostCallbacks` with
  `catch_unwind` at every FFI boundary) and sans-IO bridge server.
- `crates/blaze-proc-macro/`: the bridge's server, the sandbox that serves the package's files
  and variables read-only and records every read, confined native build-script execution
  (`script.rs`, `native_script.rs`), and the expansion record.

A module that cannot be built or run is an error that names the macro. It is never run
unconfined in its place.

## Keys

An expansion is a row of its crate's results table, `base -> read list -> answer`
(`crates/blaze-proc-macro/src/record.rs`):

- The base is computed from text before the run: the module's digest, the macro's index, name
  and kind, the edition, and the input's and the attribute's tokens as the macro sees them
  (kind, spacing and text; never a position or a context, which it cannot see).
- The read list names what the run read (`env:NAME`, `file:path`, `dir:path`, `stat:path`,
  paths from the workspace root) and the answer each had. A lookup values each now, so a
  changed file or variable misses exactly the expansions that read it.
- The answer is the expansion in canonical bytes. Two runs of one key write equal bytes
  wherever the checkout is; two answers under equal reads and digests are refused (rule 21).

## The runtime inside `blaze`, the identity without it

- The native proc-macro host (`host.rs`) is linked into `blaze`, behind blaze-cli's feature
  `sandbox` (on by default): no helper process, no second executable, one code path. A command
  that expands nothing must not pay for it.
- blaze-proc-macro is split by its feature `runtime`. Without it are a module's identity and
  key, the module store's lookup and the expansion record's key and lookup, so a command that
  only asks whether an answer is kept links no runtime driver. With it are the host, the bridge's
  server and the build scripts' run.

## Environment variables

None. The built-in comptime patch library (`serde_derive`, `bytemuck_derive`, `thiserror-impl`,
`derive_more`, `strum_macros`, `paste`) is the caller's choice, `ComptimePatch::On` or `Off` in
`ProcMacrosOpts` (`crates/blaze-proc-macro/src/hook.rs`); every command passes `On`. There is no
external rust-analyzer proc-macro server route: `BLAZE_PROC_MACRO_SRV` and
`BLAZE_NO_COMPTIME_PATCH` are deleted, and a proc-macro crate with no compiled module is refused
by name (`Finding::MissingModule`).

