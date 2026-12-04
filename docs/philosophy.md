---
status: current
summary: "Blaze's 2040 philosophy: LLM-first strict explicit language and bstd, zero-LCD hardware-floor native primitives, self-hosted content-addressed formal verification, Code DB as source of truth, and universal sandboxed SFI/hypervisor execution and direct-style actors."
---
# Blaze 2040 Philosophy

Blaze is designed from first principles for the 2040 era in which **LLMs author, refactor, and formally verify systems software** alongside humans. Every architectural choice across the language, standard library (`bstd`), compiler, runtime, and tooling flows from five enduring principles. Keep this document crisp and non-redundant; record lasting owner philosophy and directional insights here rather than scattering them across ephemeral notes.

## 1. 2040 LLM-First Language & `bstd`

Optimize for **unambiguous intent, local verifiability, and machine-checkable contracts** — never for minimizing keystrokes.

- **Strict, verbose, self-documenting types:** Prefer explicit policy enums (`CopyPolicy`, `BypassPolicy`, `FuaMode`), strong domain newtypes (`Lba`, `MrKey`, `NumaNode`, `ByteLen`), named `#[blaze::args]` option structs, and linear `#[blaze::linear]` proof/obligation types over bare `bool` flags, raw integers, or ambient defaults.
- **Explicit capabilities (`using`):** Allocators (`using alloc: Alloc<'_>`), clocks, storage, network handles, randomness, and OS authorities are passed explicitly and narrowed monotonically. Nothing a computation depends on is hidden or ambient.
- **Zero ambiguity, zero silent degradation:** LLMs write specialized, explicit code effortlessly; ambiguity, hidden fallbacks, and silent behavioral drift are what cause subtle bugs. When an invariant cannot hold, refuse it loudly by name.
- **Own every layer:** Blaze vertically owns language extensions (`#[blaze::reflect]`, `inline for`, `#[blaze::soa]`, `region`, `DropWith`, pattern types), pinned `std`, `bstd`, LIR/SOTA codegen, ABI, runtime, and tooling. When missing expressiveness causes boilerplate or runtime cost, extend the language or graduate the primitive into `bstd` instead of working around it.

## 2. Zero-LCD Hardware Floor (100% Pure Rust, Zero C Wrappers)

Never design `bstd` around a Lowest-Common-Denominator (LCD) POSIX ceiling.

- **Optimal native primitives per target:**
  - **Linux (7.0+):** `io_uring` (`URING_CMD`, `SEND_ZC`, `RECV_MULTISHOT`, `PBUF_RING`, `IOPOLL`, `RWF_ATOMIC`), `AF_XDP`, Mellanox `uverbs` RDMA, `FICLONE`, `FALLOC_FL_PUNCH_HOLE`, `getdents64`, KVM.
  - **macOS:** `kqueue`, APFS `clonefile`, `F_BARRIERFSYNC`, `F_PUNCHHOLE`, `getattrlistbulk`, `F_NOCACHE`, anonymous-only `Hypervisor.framework`, Metal unified memory.
  - **Windows (`x86_64` & `arm64`):** `IOCP`, Winsock `RIO`, `ReFS` extents (`FSCTL_DUPLICATE_EXTENTS_TO_FILE`), `FSCTL_SET_ZERO_DATA`, `NtQueryDirectoryFile`, `WaitOnAddress`, Job Objects & AppContainer, `WHPX`.
  - **Bare Metal / Unikernels:** Direct pure-Rust NVMe 64-byte SQE / 16-byte CQE queues, NIC descriptor rings, MMIO, and hardware interrupts.
- **Zero cost vs optimal raw syscalls:** Thin static abstractions (`comptime`, probed `FsCaps` / `MachineCaps`, `using` capabilities — zero vtables, zero heap, zero hidden copies) compile to the exact instructions and syscalls of optimal hand-written platform code.
- **First-class typed native escape hatches:** Where no lossless portable abstraction exists, expose the platform-specific primitive directly as a typed capability (`bstd::os::{linux,macos,windows,baremetal}` over `crates/blaze-sys`) rather than a leaky LCD wrapper.
- **Zero C wrapper libraries:** Talk directly to kernel ABIs and hardware queues in pure `#![no_std]` Rust — no `libibverbs`, `libspdk`, `liburing`, or `libc` shims.

## 3. 2040 Self-Hosted Formal Verification (Beyond Lean)

Formal verification must be **incremental, compositional, and native to the language** — not an external proof script that drifts behind the compiler.

- **Inline specs, out-of-band proof certificates:** Functions carry concise inline specifications and invariants (`requires`, `ensures`, `invariant`, `refines`), while machine-checked proof certificates live out of band in the content-addressed store under:
  ```text
  ProofKey = BLAKE3(body, spec, callee_specs)
  ```
  Editing a callee's implementation without changing its `spec` invalidates **zero** caller proofs.
- **Gradual `unsafe` proof escalation:** Safe Blaze code proves 99% of invariants structurally through types (`Soa`, `region`, `using`, views, `&out`, `Pod`, `GhostCell`). Every `unsafe` block is a visible, tracked proof obligation (*"this `unsafe` is unproven — prove it!"*) that can be discharged incrementally without blocking iteration.
- **FBIP + `refines` kernels:** Write ~90% of logic in pure, Functional-But-In-Place (FBIP) style that Blaze's optimizer lowers to zero-overhead in-place mutation. For the remaining extreme hardware-floor imperative, lock-free, or SIMD kernels, LLMs synthesize `refines` proofs linking the optimized implementation to a 5-line pure functional spec, verified by a tiny, zero-TCB self-hosted proof kernel (and Lean 4 strictly for tiny zero-TCB binary checkers like `blaze-sfi-verify` and single-source generated tables).

## 4. Code DB as Source of Truth

Text files on disk are a **human/Git projection and export format**, not the compiler's primary representation.

- The long-term source of truth is a **content-addressed, queryable Code DB** storing normalized ASTs, item-grained identities, inline specs, `unsafe` proof obligations, content-addressed proof certificates, call/dependency graphs, lint findings, and live cross-run performance profiles (`BPG1`).
- Every query, codemod, proof check, and incremental rebuild operates directly on item-grained records in the Code DB (`crates/blaze-cas`) rather than reparsing or invalidating whole files or crates.

## 5. Universal Sandboxed Execution, Direct-Style Actors & Edge Targets

Security, determinism, live migration, and zero-overhead execution are one unified design across servers, developer machines, and edge targets.

- **Tier 0 (`#[blaze::reflect]` + `inline for` + `#[blaze::soa]`):** Compile-time reflection eliminates proc macros altogether for Blaze and `bstd` code.
- **Tier 1 (Lean-4-verified base-relative AArch64 SFI — zero WASM):** Pure-Rust proc macros, pure-Rust `build.rs`, and generic Rust `std` programs compile to base-relative offset-addressed AArch64 SFI (`blaze-sfi-verify`, zero `SVC`, `x26` base register + in-slice shadow stack + `x23` `std::sys::pal::ix` / deterministic `host_comptime_frame` hostcalls). Even ordinary Rust `std` binaries compiled this way are **sandboxed, deterministic, and 100% relocatable / live-migratable across nodes at native speed without WASM**.
- **Tier 2 (Cross-OS deterministic hypervisor):** Shelling-out `build.rs` (`Command::new`, C toolchains) and explicit opt-in `unsafe`/C/FFI run inside Blaze's cross-OS deterministic hypervisor (`hvbox` on macOS, KVM on Linux, WHPX on Windows) driving one sans-IO `DeterministicSentry` with hermetic mounts and exact read tracing.
- **Direct-style share-nothing actors (`bstd::actors`):** Built atop SFI isolation with three orthogonal primitives — straight-line `.do` (`TenantMemorySlice` + `BlockVolume`), share-nothing `actors.spawn` + `tcp.rebind` (zero `Arc<Mutex>`, zero raw OS threads), and `Inbox<M>` + passive non-cancelling `wait_any` (forbidding destructive `select!`) + loop-top `#[blaze::hot_loop]` safepoints — adding **zero-disconnect V1->V2 live code hot-reload**, **10–100x smaller tenant slices**, and **compile-time `using` capabilities**.
- **Zero-bloat edge & browser target (`blaze-js`):** Compiles safe Blaze directly to clean, idiomatic, zero-bloat ES2024 JavaScript/TypeScript for Cloudflare Workers and browsers without shipping a heavy WASM runtime.
