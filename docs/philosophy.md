---
status: current
summary: "Blaze's 2040 philosophy: LLM-first strict explicit language and bstd, zero-LCD hardware-floor native primitives, self-hosted content-addressed formal verification, opt-in semantic queries via private ix Code DB, and universal sandboxed SFI/hypervisor execution and direct-style actors."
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
  6. **First-class `comptime`.** Inspect fields and variants with `#[blaze::reflect]` and `inline for`. Synthesize structs and enums with Zig-style `comptime fn(...) -> type`.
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
  - **Myhill-Nerode FSM Minimization** (`crates/blaze-machine/src/myhill_nerode/mod.rs`) collapsing observationally equivalent `machine` states to the unique canonical minimal automaton.

## 4. Item Records, Unified `bzcode10`, Persistent `WarmCodeImage` & Join-Semilattice `.blzpgo`

Text files on disk are a **human/Git projection and export format**, not the compiler's primary representation.

- **Item-grained compilation:** Local checks and builds operate offline on source files and content-addressed compiler records.
- **Semantic Code DB:** The private ix service provides semantic queries through `blaze query` after `blaze login` connects an organization.
- **ONE unified `bzcode10` JIT=AOT codegen pipeline:** Interactive JIT execution and standalone AOT binaries share **one** optimizing pipeline emitting `bzcode10` machine-code records (`crates/blaze-tier/src/record/form.rs`). There is no split debug-JIT vs separate LLVM-AOT backend that diverges in semantics or performance.
- **Persistent zero-re-JIT `WarmCodeImage`:** Compiled slot images (`WarmCodeImage` / `BZEX01`, planned via `crates/blaze-run/src/warm_reuse.rs`) persist cleanly on disk and `mmap` straight from the kernel page cache on unchanged reruns (`DirectMmap`: zero re-JIT, zero SOTA CAS rescan, zero image rewrite, zero heap allocation). On incremental edits, unchanged slots carry forward directly from the prior image while only edited or newly hot slots compile or tier up.
- **Portable profiles.** [`blaze-portable-pgo`](../crates/blaze-portable-pgo/src/lib.rs) keys `BLZPGO01` observations by content identity. Merging takes the maximum for each key and source bucket (`CiShard`, `ReleaseAttested`, `LocalRun`), so replay and merge order cannot change the result.

## 5. Universal Sandboxed Execution, Capability Isolation & Attested Prebuilts

Security, determinism, live migration, and zero-overhead execution are one unified design across servers, developer machines, and edge targets.

- **Tier 0.** [Blaze editions](plan/design/edition.md) from `blaze-2026.11` ban `macro_rules!` and procedural macros. Rust 2015–2024 retain both for crates.io compatibility under the [native execution policy](plan/design/proc-macros.md).
- **Tier 1 target.** Pure Rust proc macros and build scripts should run under AArch64 software fault isolation (SFI). The [current proc-macro host](plan/design/proc-macros.md) runs `verified-safe` modules in process with explicit grants. It rejects `sfi-verified` modules because the SFI executor is unavailable.
- **Compiler-enforced `x23` PAL capability sandboxing by default (`crates/blaze-cap`):** Every SFI hostcall crosses the sans-IO `CapabilityBroker` (`x23` PAL), which checks fine-grained monotonically attenuated `FsRule`, `NetRule`, `EnvRule`, `ProcRule`, and `ResourceLimits` policies and returns unforgeable Rule-74 `CapGrant` tokens. Per-crate capability attenuation (`CrateCapabilityTable`) defaults transitive dependencies to **`NONE`** (`pure_dependency`), eliminating ambient supply-chain authority. Deterministic embedded `.blzcap` (`BLZCAP01`) manifests are verified once on load (`VerifiedCapManifest`), and native C FFI receives automatic Tier-2 OS confinement (macOS Seatbelt SBPL / Linux Landlock ABI v4 via `crates/blaze-cap/src/os_profile.rs`).
- **Tier 2 target.** Native tools, unsafe code and FFI should run under hypervisor isolation (`hvbox` on macOS). That route requires owner permission. The [current host](plan/design/proc-macros.md) runs remaining proc-macro modules in a worker confined by Seatbelt on macOS or Landlock and seccomp on Linux.
- **Prebuilt `blaze run` bundles.** The [verifier](../crates/blaze-fetch/src/attested.rs) accepts only binaries or JIT records, a manifest, checksums and an optional profile. It checks GitHub Actions issuer and workflow claims, SLSA v1 metadata and payload digests. The claims need an authenticated source because `BZPA01` carries no issuer signature. A mismatch stops execution with `SecurityRefusal`. Missing attestation defaults to a source build. `--require-attested` refuses it and `--from-source` skips probes.
- **Direct-style share-nothing actors (`bstd::actors`):** Built atop SFI isolation with three orthogonal primitives — straight-line `.do` (`TenantMemorySlice` + `BlockVolume`), share-nothing `actors.spawn` + `tcp.rebind` (zero `Arc<Mutex>`, zero raw OS threads), and `Inbox<M>` + passive non-cancelling `wait_any` (forbidding destructive `select!`) + loop-top `#[blaze::hot_loop]` safepoints — adding **zero-disconnect V1->V2 live code hot-reload**, **10–100x smaller tenant slices**, and **compile-time `using` capabilities**.
- **Zero-bloat edge & browser target (`blaze-js`):** Compiles safe Blaze directly to clean, idiomatic, zero-bloat ES2024 JavaScript/TypeScript for Cloudflare Workers and browsers without shipping a heavy WASM runtime.
