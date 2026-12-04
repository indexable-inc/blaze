---
status: current
summary: "Blaze's 2040 philosophy: LLM-first strict explicit language and bstd, zero-LCD hardware-floor native primitives, self-hosted content-addressed formal verification, Code DB as source of truth, and universal sandboxed SFI/hypervisor execution and direct-style actors."
---
# Blaze 2040 Philosophy

Blaze is designed from first principles for the 2040 era in which **LLMs author, refactor, and formally verify systems software** alongside humans. Every architectural choice across the language, standard library (`bstd`), compiler, runtime, and tooling flows from these enduring principles. Keep this document crisp and non-redundant; record lasting owner philosophy and directional insights here rather than scattering them across ephemeral notes.

## 1. 2040 LLM-First Language & `bstd`

Optimize for **unambiguous intent, local verifiability, and machine-checkable contracts** — never for minimizing keystrokes.

- **Strict, verbose, self-documenting types:** Prefer explicit policy enums (`CopyPolicy`, `BypassPolicy`, `FuaMode`), strong domain newtypes (`Lba`, `MrKey`, `NumaNode`, `ByteLen`), named `#[blaze::args]` option structs, and linear `#[blaze::linear]` proof/obligation types over bare `bool` flags, raw integers, or ambient defaults.
- **Explicit capabilities (`using`):** Allocators (`using alloc: Alloc<'_>`), clocks, storage, network handles, randomness, and OS authorities are passed explicitly and narrowed monotonically. Nothing a computation depends on is hidden or ambient.
- **Zero ambiguity, zero silent degradation:** LLMs write specialized, explicit code effortlessly; ambiguity, hidden fallbacks, and silent behavioral drift are what cause subtle bugs. When an invariant cannot hold, refuse it loudly by name.
- **Own every layer:** Blaze vertically owns language extensions, pinned `std`, `bstd`, LIR/SOTA codegen, ABI, runtime, and tooling. When missing expressiveness causes boilerplate or runtime cost, extend the language or graduate the primitive into `bstd` instead of working around it.
- **The 8 Orthogonal 2040 Language Changes:**
  1. **Effect Rows & `pure fn`:** Explicit, composable effect signatures (`alloc`, `io`, `panic`, `block`, `diverge`) checked statically, with `pure fn` denoting total effect-free computation.
  2. **Inline Refinements:** Single-value and relational refinements (`T is PAT`, `requires`, `ensures`, `invariant`) verified at item granularity without external proof glue.
  3. **View Borrows:** Disjoint structural field projections (`&self.{a, b}`, `&mut self.{x}`) eliminating artificial struct splitting and borrow-checker contortions.
  4. **`&out T`:** First-class write-only uninitialized out-references eliminating `MaybeUninit` ceremony, redundant zero-initialization, and return-value moves.
  5. **Parametric `#[blaze::linear]` + `DropWith<C>`:** Must-use linear obligations discharged explicitly with a typed context or allocator `C` — zero hidden drop side effects and zero stored allocators.
  6. **First-Class `comptime` via NbE:** Normalization-by-Evaluation (`crates/blaze-code-db/src/nbe.rs`) delivering canonical beta-eta normal forms and compile-time reflection (`#[blaze::reflect]`, `inline for`) without opaque proc macros.
  7. **Universal `become` + `machine`:** Guaranteed tail calls (`become`) and first-class finite state machines (`machine`) lowered directly to zero-overhead, Myhill-Nerode minimized dispatch.
  8. **`#[repr(soa|wire(v1))]`:** Declarative Structure-of-Arrays memory layouts (`#[repr(soa)]`) and canonical versioned zero-copy wire formats (`#[repr(wire(v1))]`) owned by the compiler rather than ad-hoc derive macros.
- **Semantic deny-by-default `unused-dependency`:** Every declared dependency must be genuinely referenced by the crate's lexed/resolved code (`crates/blaze-cli/src/unused_deps.rs`, enforced strictly in `blaze ci`), preventing phantom dependency graphs, wasted compile time, and excess capability surface.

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

## 3. 2040 Self-Hosted Formal Verification & Compiler Theory Foundations

Formal verification must be **incremental, compositional, and native to the language** — not an external proof script that drifts behind the compiler.

- **Inline specs, out-of-band proof certificates:** Functions carry concise inline specifications and invariants (`requires`, `ensures`, `invariant`, `refines`), while machine-checked proof certificates live out of band in the content-addressed store under:
  ```text
  ProofKey = BLAKE3(body, spec, callee_specs)
  ```
  Editing a callee's implementation without changing its `spec` invalidates **zero** caller proofs.
- **Gradual `unsafe` proof escalation:** Safe Blaze code proves 99% of invariants structurally through types (`Soa`, `region`, `using`, views, `&out`, `Pod`, `GhostCell`). Every `unsafe` block is a visible, tracked proof obligation (*"this `unsafe` is unproven — prove it!"*) that can be discharged incrementally without blocking iteration.
- **FBIP + `refines` kernels:** Write ~90% of logic in pure, Functional-But-In-Place (FBIP) style that Blaze's optimizer lowers to zero-overhead in-place mutation. For the remaining extreme hardware-floor imperative, lock-free, or SIMD kernels, LLMs synthesize `refines` proofs linking the optimized implementation to a 5-line pure functional spec, verified by a tiny, zero-TCB self-hosted proof kernel (and Lean 4 strictly for tiny zero-TCB binary checkers like `blaze-sfi-verify` and single-source generated tables).
- **Static verification & refinement cores (`crates/blaze-formal`):**
  - **Octagons** (`crates/blaze-formal/src/octagon.rs`) for relational two-variable (`±x ± y <= c`) bounds and array/slice safety without exponential SMT overhead.
  - **Size-Change Termination (SCT)** (`crates/blaze-formal/src/sct.rs`) proving loop and recursion termination statically so verified loops run with **zero runtime fuel**.
  - **Translation Validation** (`crates/blaze-formal/src/tv.rs`) verifying LIR optimizations per function so the optimizing compiler stays **out of the Trusted Computing Base (TCB)**.
  - **CEGAR** (`crates/blaze-formal/src/cegar.rs`) counterexample-guided abstraction refinement for discharging non-trivial invariants automatically.
  - **Rely-Guarantee** (`crates/blaze-formal/src/rely_guarantee.rs`) for modular, compositional proofs of shared-state concurrency.
  - **Stuttering Simulation** (`crates/blaze-formal/src/stutter.rs`) proving optimized multi-step implementations refine high-level specs across internal stutter steps.
- **Concurrency & liveness verification (`crates/blaze-sim/src/formal`):**
  - **Optimal Source-DPOR** (`crates/blaze-sim/src/formal/dpor.rs`) exploring exact Mazurkiewicz trace equivalence classes with zero redundant interleavings.
  - **Wing-Gong Linearizability** (`crates/blaze-sim/src/formal/linearizability.rs`) checking concurrent histories against sequential reference specifications.
  - **Generalized Büchi Liveness** (`crates/blaze-sim/src/formal/buchi.rs`, `crates/blaze-machine/src/buchi.rs`) with nested-DFS lasso detection proving progress and weak fairness.
- **SOTA LIR & state-machine optimization:**
  - **GVN-PRE** (`crates/blaze-lir/src/pre.rs`) unifying global value numbering with partial redundancy elimination.
  - **Defunctionalization** (`crates/blaze-lir/src/defunc.rs`) converting higher-order closures and indirect calls into direct, statically analyzable tagged dispatch.
  - **Myhill-Nerode FSM Minimization** (`crates/blaze-lir/src/fsm_min.rs`, `crates/blaze-machine/src/myhill_nerode.rs`) collapsing observationally equivalent `machine` states to the unique canonical minimal automaton.

## 4. Code DB, Unified `bzcode10`, Persistent `WarmCodeImage` & Join-Semilattice `.blzpgo`

Text files on disk are a **human/Git projection and export format**, not the compiler's primary representation.

- **Foundational shift to alpha-equivalent `SemanticItemId` identity:** Every item is identified by its De Bruijn canonical BLAKE3 `SemanticItemId` (`crates/blaze-code-db/src/semantic_id.rs`), ignoring local names, whitespace, comments, and source spans, and referencing callees by their `SemanticItemId` Merkle DAG. Renaming locals, reformatting, or moving a function across files/modules updates only the human-path projection and invalidates **zero** callers, proof certificates, `.blzpgo` profiles, or `WarmCodeImage` slots.
- **Queryable item-grained Code DB:** Normalized ASTs, inline specs, `unsafe` proof obligations, proof certificates, call/dependency graphs, lint findings, and performance profiles live as immutable content-addressed item records (`crates/blaze-cas`, `crates/blaze-code-db`).
- **ONE unified `bzcode10` JIT=AOT codegen pipeline:** Interactive JIT execution and standalone AOT binaries share **one** optimizing pipeline emitting `bzcode10` machine-code records (`crates/blaze-tier/src/record/form.rs`). There is no split debug-JIT vs separate LLVM-AOT backend that diverges in semantics or performance.
- **Persistent zero-re-JIT `WarmCodeImage`:** Compiled slot images (`WarmCodeImage` / `BZBI01`, planned via `crates/blaze-run/src/warm_reuse.rs`) persist cleanly on disk and `mmap` straight from the kernel page cache on unchanged reruns (`DirectMmap`: zero re-JIT, zero SOTA CAS rescan, zero image rewrite, zero heap allocation). On incremental edits, unchanged slots carry forward directly from the prior image while only edited or newly hot slots compile or tier up.
- **Content-addressed join-semilattice `.blzpgo` profiles:** Portable profiles (`BLZPGO01`, `crates/blaze-lir/src/portable_pgo.rs`) live separately from compiled code and are keyed strictly by content identity — never host paths, timestamps, or checkout-local IDs. Merging profiles is a commutative, associative, idempotent join-semilattice (`a ⊔ b` via pointwise per-bucket `max` across `CiShard`, `ReleaseAttested`, and `LocalRun`), so profiles from CI shards, attested releases (`profile.blzpgo`), and local runs combine in any order with zero double-counting.

## 5. Universal Sandboxed Execution, Capability Isolation & Attested Prebuilts

Security, determinism, live migration, and zero-overhead execution are one unified design across servers, developer machines, and edge targets.

- **Tier 0 (`#[blaze::reflect]` + `inline for` + `#[repr(soa)]`):** Compile-time reflection eliminates proc macros altogether for Blaze and `bstd` code.
- **Tier 1 (Lean-4-verified base-relative AArch64 SFI — zero WASM):** Pure-Rust proc macros, pure-Rust `build.rs`, and generic Rust `std` programs compile to base-relative offset-addressed AArch64 SFI (`blaze-sfi-verify`, zero `SVC`, `x26` base register + in-slice shadow stack + `x23` `std::sys::pal::ix` / deterministic `host_comptime_frame` hostcalls). Even ordinary Rust `std` binaries compiled this way are **sandboxed, deterministic, and 100% relocatable / live-migratable across nodes at native speed without WASM**.
- **Compiler-enforced `x23` PAL capability sandboxing by default (`crates/blaze-cap`):** Every SFI hostcall crosses the sans-IO `CapabilityBroker` (`x23` PAL), which checks fine-grained monotonically attenuated `FsRule`, `NetRule`, `EnvRule`, `ProcRule`, and `ResourceLimits` policies and returns unforgeable Rule-74 `CapGrant` tokens. Per-crate capability attenuation (`CrateCapabilityTable`) defaults transitive dependencies to **`NONE`** (`pure_dependency`), eliminating ambient supply-chain authority. Deterministic embedded `.blzcap` (`BLZCAP01`) manifests are verified once on load (`VerifiedCapManifest`), and native C FFI receives automatic Tier-2 OS confinement (macOS Seatbelt SBPL / Linux Landlock ABI v4 via `crates/blaze-cap/src/os_profile.rs`).
- **Tier 2 (Cross-OS deterministic hypervisor):** Shelling-out `build.rs` (`Command::new`, C toolchains) and explicit opt-in `unsafe`/C/FFI run inside Blaze's cross-OS deterministic hypervisor (`hvbox` on macOS, KVM on Linux, WHPX on Windows) driving one sans-IO `DeterministicSentry` with hermetic mounts and exact read tracing.
- **GitHub Actions–only OIDC SLSA v1 minimal-build attestation for prebuilt `blaze run`:** Prebuilt artifact execution (`crates/blaze-fetch/src/attested.rs`, `.github/actions/publish-artifact/action.yml`) accepts **only** minimal build bundles (`bin/<bin>` or `records/<hex>.blzrec`, optional `profile.blzpgo`, `manifest.json`, and `SHA256SUMS` — refusing source files, secrets, symlinks, and path traversal) bound by keyless GitHub Actions OIDC SLSA v1 provenance (`https://token.actions.githubusercontent.com` + strict `.github/workflows/<file>.yml|yaml@refs/...` workflow identity) into a verify-once Rule-74 `VerifiedPrebuiltArtifact`. `blaze run` **never** runs an unattested binary: if no attested GitHub Actions release exists or an unattested asset is encountered, it prints a clear warning with copy-paste `.github/actions/publish-artifact` setup instructions and compiles safely from source (`--from-source` builds locally without warning; `--require-attested` fails loudly rather than compiling; any tampered or forged attestation halts immediately with `SecurityRefusal` and zero fallback).
- **Direct-style share-nothing actors (`bstd::actors`):** Built atop SFI isolation with three orthogonal primitives — straight-line `.do` (`TenantMemorySlice` + `BlockVolume`), share-nothing `actors.spawn` + `tcp.rebind` (zero `Arc<Mutex>`, zero raw OS threads), and `Inbox<M>` + passive non-cancelling `wait_any` (forbidding destructive `select!`) + loop-top `#[blaze::hot_loop]` safepoints — adding **zero-disconnect V1->V2 live code hot-reload**, **10–100x smaller tenant slices**, and **compile-time `using` capabilities**.
- **Zero-bloat edge & browser target (`blaze-js`):** Compiles safe Blaze directly to clean, idiomatic, zero-bloat ES2024 JavaScript/TypeScript for Cloudflare Workers and browsers without shipping a heavy WASM runtime.
