#import "template.typ": paper, booktable, formal-block
#import "figures.typ": fig-pipeline, fig-cas-soundness, fig-confinement, fig-witness

#show: paper.with(
  title: [Blaze: Co-Designing a Language, Compiler, Standard Library, and Sandboxed Runtime],
  short-title: "Blaze: Co-Designing a Language, Compiler, Standard Library, and Sandboxed Runtime",
  authors: ((
    name: "Andrew Gazelka",
    affiliation: "Indexable, Inc.",
    email: "andrew@ix.dev",
    website: "https://ix.dev/blaze",
    website-label: "ix.dev/blaze",
  ),),
  date: "December 2026",
  doc-date: datetime(year: 2026, month: 12, day: 7),
  venue-note: [
    Indexable, Inc. · #link("https://github.com/indexable-inc/blaze")[github.com/indexable-inc/blaze] · #link("https://ix.dev/blaze")[ix.dev/blaze] · #link("https://ix.dev/blaze/charter")[charter]
  ],
  abstract: [
    Conventional Rust toolchains compose independent horizontal layers—Cargo, `rustc`, LLVM, system linkers, and ambient OS libraries—inheriting crate-level rebuilds, multi-gigabyte `target/` directories, C-oriented backend assumptions, and unsandboxed compile-time execution. High-concurrency CI and automated coding agents amplify these costs, while lower software-authoring costs make co-designing the full stack practical. We present *Blaze*, a self-hosted Rust system co-designing four layers across 260 workspace crates with zero `rustc` invocations: (1) an opt-in *language* superset adding linear, range, and error-union types, explicit layouts and capabilities, compile-time reflection, and checked contracts while preserving drop-in standard Rust compatibility; (2) a content-addressed *compiler* backed by the OS page cache, succinct storage and synchronization, a non-LLVM backend with streaming cold instruction selection, and witness-table generics; (3) a capability-based `#![no_std]` *standard library* (`bstd`) built on direct OS interfaces and sans-IO cores; and (4) a *sandboxed runtime* unifying lazy JIT execution, profile-guided tier-up, Lean-4-verified AArch64 Software Fault Isolation with deterministic instruction fuel, and fault-injected simulation. Blaze achieves 4.69~ms warm no-op checks, 24--39~ms incremental edits, 0.11~s warm and 30.5~s clean-cold `blaze check -p blaze-cli`, 0.96--1.01#sym.times `rustc`/LLVM throughput on `blaze-zstd`, and self-hosted Linux ARM64 releases.
  ],
)

// ============================================================================
// 1. INTRODUCTION
// ============================================================================
= Introduction

Systems toolchains have historically been assembled from independent horizontal layers to amortize engineering effort. Rust gained mature code generation and ecosystem reach by stacking Cargo atop `rustc`, `rustc` atop LLVM @lattner2004llvm, LLVM atop system linkers, and `std` atop ambient POSIX and `libc` interfaces.

Four structural costs follow directly from those horizontal boundaries:
- *Crate-granular invalidation and duplicated build trees.* Compiling whole crates keyed to local checkout paths forces small edits to trigger crate-wide rebuilds and relinking while duplicating tens of gigabytes of `target/` state across checkouts and worker sandboxes.
- *Over-optimizing cold code and multiplying generics.* Roughly 98% of functions compiled during development and testing are cold, yet every function traverses heavyweight optimization and eager monomorphization. Across Blaze's own workspace, 70,925 source bodies expanded into 781,591 monomorphized instances (an 11.0#sym.times blowup).
- *Ambient OS authority and unconfined build execution.* Implicit global heaps, clocks, filesystems, and sockets entangle application logic with host state, while procedural macros and `build.rs` scripts execute arbitrary native binaries with full developer credentials.
- *C-oriented backend assumptions.* Lowering Rust into an IR designed for C and C++ erases layout, aliasing, and effect guarantees, leaving the backend to rediscover them heuristically.

High-concurrency continuous integration and automated coding agents sharpen each of these bottlenecks, because fleets of parallel workers issue hundreds of edits per hour against shared repositories and must treat generated code and third-party build scripts as untrusted inputs. At the same time, lower software-authoring costs make co-designing the language, compiler, standard library, and runtime together practical rather than prohibitive.

Blaze is governed by two explicit commitments documented in its public #link("https://ix.dev/blaze/charter")[charter]: standard Rust crates compile unchanged and preserve well-defined behavior, while Blaze's extensions remain strictly opt-in; and compile-time execution and builds are hermetic, deterministic, and fail-closed by default, never relaxing isolation or determinism for compile speed. Within those constraints, Blaze resolves engineering trade-offs lexicographically: incremental checks, lints, and selective tests first; cross-worktree and remote reuse second; memory footprint third; cold compile latency fourth; non-blocking storage reclamation fifth; and disk footprint last.

@fig-pipeline illustrates the end-to-end architecture, and @tab-arch maps Blaze's four co-designed layers. The remainder of the paper walks through each layer—the language (@sec-lang), compiler (@sec-compiler), standard library (@sec-bstd), and sandboxed runtime (@sec-runtime)—followed by empirical evaluation and limitations (@sec-eval) and discussion and related work (@sec-discussion).

#figure(
  kind: image,
  scope: "parent",
  placement: top,
  fig-pipeline(),
  caption: [End-to-end Blaze architecture. Normalized item keys drive demand-driven queries over immutable records read straight from the OS page cache. Lazy JIT execution and standalone AOT export share one non-LLVM backend split across a streaming cold path and an optimizing hot path.],
) <fig-pipeline>

#figure(
  scope: "parent",
  placement: top,
  booktable(
    columns: (1.15fr, 2.40fr, 1.55fr),
    align: (left, left, left),
    text-size: 7.9pt,
    header: ([Pillar], [Core Mechanisms], [Co-Design Payoff]),
    rows: (
      ([*1. Language* (@sec-lang)], [Drop-in standard Rust; opt-in linear, range (`u32 is 0..=100`), and error-union (`ErrA | ErrB`) types; explicit capabilities and contextual allocation regions; `#[repr(soa)]`/`#[repr(wire)]`; `#[blaze::reflect]` + `inline for`; `requires`/`ensures` contracts; direct-style actors.], [Intent declared and checked statically; eliminates proc macros and feeds verified facts (`Op::Assume`) to the backend.]),
      ([*2. Compiler* (@sec-compiler)], [Item-granular page-cache CAS, read-addressed keys, DBSP Code DB over Daciuk FST, rateless IBLT & $"GF"(2^8)$ RLNC, `RibbonFilter`/`PtrHash`/`RE-PGM`/BP tree/rANS/Elias--Fano, `MiDAS` + `S3-FIFO`, flat `ZIR`/`AIR`, 231 fused $O(1)$ lints, colored e-graphs, TPDE cold isel, VWT generics, ARM64 TBI, incremental `mmap` linker.], [Millisecond shared-worktree checks, LLVM-competitive AArch64 hot code without paying opt-tier cost on cold code, 16.5~ms incremental Mach-O patches.]),
      ([*3. Standard Library* (@sec-bstd)], [Capability-based `#![no_std]` `bstd` over direct kernel ABIs (`io_uring`, `AF_XDP`, `mlx5`, `kqueue`, APFS, IOCP, WHPX, NVMe), sans-IO cores, zero ambient state, dual typed non-terminal (`blaze-api`, REPL, RPC, MCP) and terminal (`blaze-shell`) surfaces.], [Identical business logic on production hardware and deterministic simulator; structured tooling over one typed core.]),
      ([*4. Sandboxed Runtime* (@sec-runtime)], [Lazy JIT over `CodeRecord`s + `--bundle`, `BPG3` profiles with shared profile seeding, Tier-0 reflection, Tier-1 Lean-4-verified AArch64 SFI (`x26` slice, 0 `SVC`, `x27` instruction fuel), Tier-2 `hvbox`/KVM/WHPX, `blaze-cert` CIC kernel, 230 Lean~4 theorems, `blaze-sim` DST + `blaze-check` DPOR.], [Fail-closed native sandboxing with zero WASM tax, un-hangable exact-instruction tests, and crash-tested durability.]),
    ),
  ),
  caption: [*Blaze's four co-designed layers.* Spanning 260 self-hosted workspace crates with zero `rustc` invocations.],
) <tab-arch>

// ============================================================================
// 2. LANGUAGE
// ============================================================================
= Language Co-Design <sec-lang>

Ordinary Rust crates compile unchanged under pinned-nightly semantics. Under Blaze's opt-in edition, language extensions exist specifically to give the compiler, standard library, and runtime explicit structure that a C-oriented toolchain has to guess.

Blaze divides compilation responsibility across three explicit layers (@tab-contract). Authors and check-time lints declare memory layout, capabilities, and effects; deterministic functional lowering erases combinators, closures, and state machines; and the backend focuses solely on hardware lowering.

#figure(
  scope: "parent",
  placement: top,
  booktable(
    columns: (1.05fr, 1.65fr, 2.25fr),
    align: (left, left, left),
    text-size: 8.0pt,
    header: ([Layer], [Owned Responsibility], [Compiler and Language Mechanism]),
    rows: (
      ([*1. Author & Lints*], [Memory layout, capabilities, effects, complexity, and constant-time secrecy.], [Declarative `#[repr(soa)]`/`#[repr(wire)]`, explicit capabilities, effect rows, check-time lints, and profile-guided diagnostics.]),
      ([*2. Functional Erasure*], [Deterministic removal of high-level composition, iterators, closures, and state machines.], [Defunctionalization, inlining, scalar replacement, pure-call GVN, stream fusion, bounds-check hoisting, and guaranteed tail calls.]),
      ([*3. Silicon Optimizer*], [Hardware lowering: instruction selection, register allocation, SIMD/SME2 width, scheduling, layout.], [Colored acyclic e-graphs, MemorySSA, pure-SSA machine IR, macro-op fusion, NEON/SVE/SME2/AVX2, and Ext-TSP @newell2020exttsp.]),
    ),
  ),
  caption: [*Blaze's three-layer compiler contract.* Layout and effect intent are declared and checked early so the backend focuses exclusively on hardware lowering.],
) <tab-contract>

Five opt-in language mechanisms carry most of this contract:
- *Explicit capabilities and contextual regions.* Program entry points state authority in their signature (e.g., `fn main(out: Out, dir: Dir<ReadOnly>)`). Contextual allocation regions separate allocator lifetime from container layout so standard collections carry zero stored allocator bytes and elide bump-arena teardown to zero instructions.
- *Linear, range, and error-union types.* Linear handles prevent silently dropping transactions or DMA leases on error paths; value ranges (`u32 is 0..=100`) encode bounds directly in the type; and error unions (`ErrA | ErrB`) specify failure sets without boilerplate wrapper enums.
- *Declarative layouts and compile-time reflection.* Attributes such as `#[repr(soa)]` and `#[repr(wire)]` specify column layouts and canonical wire encodings directly in source. Structured reflection (`#[blaze::reflect]` + `inline for`) replaces procedural macros across serialization and data layout, driving SoCal's recursive `FactoredTree` structure-of-arrays representation (2.81#sym.times less memory and 2.68#sym.times faster leaf mapping than `Box<Expr>`).
- *Direct-style actors.* Concurrent services compose via `.do` and passive non-cancelling `wait_any` over typed inboxes, avoiding shared locks and destructive `select!` cancellation bugs.
- *Inline verification contracts.* Functions and types attach `requires` and `ensures` clauses checked inside the compiler (@sec-runtime); discharged facts emit `Op::Assume` directly into the backend so verified code eliminates redundant bounds and null checks.

// ============================================================================
// 3. COMPILER
// ============================================================================
= Compiler, Storage, and Linker Co-Design <sec-compiler>

== Item-Granular Caching and Read-Addressed Soundness

When a developer or agent modifies one function body, the natural unit of reuse is the item rather than the crate. Blaze structures front-end analysis, linting, proof checking, and code generation as demand-driven pure queries whose outputs are immutable, byte-aligned binary records written once to append-only segments in a local content-addressed store (CAS). Small records read via `pread` into a worker's bump frame; large plain arrays map read-only via `mmap`.

Because the operating-system page cache is the sole cache, Blaze avoids both daemon heaps that inflate resident memory and persistent reverse dependency graphs that suffer write amplification. Keys exclude checkout paths, hostnames, and timestamps, so independent git worktrees and parallel CI sandboxes share every checked and compiled record automatically. The same recorded reads identify which tests depend on an edit, enabling exact selective test re-execution.

Hashing an item together with all reachable callees causes harmless signature edits to cascade across Rust's glob-imported preludes and trait implementations. Blaze separates the pre-work key $K$ (computed from trivia-free normalized tokens, item-relative positions, and the compiler's producer digest) from the sealed read list $R$ of every query observed during evaluation, including negative reads such as absent impls or unresolved names (@fig-cas-soundness). Reformatting, comments, and line-number shifts leave $K$ unchanged; conditional-compilation probes become Boolean Decision Diagram atoms evaluated once across configurations; and link-time optimization replaces batch barriers with Kahn forward-wake scheduling prioritized by Longest Processing Time critical-path weights.

#figure(
  kind: image,
  placement: top,
  fig-cas-soundness(),
  caption: [Read-addressed caching. Pre-work key $K$ locates a candidate record; verifying that every positive and negative observation in sealed read list $R$ still holds guarantees exact reuse via `mmap`.],
) <fig-cas-soundness>

#formal-block(kind: "Invariant", title: "Read-Addressed Cache Soundness")[
  Let $K$ be a length-prefixed, kind-tagged pre-work key over normalized item tokens and producer identity, and let $R$ record every query--answer pair $(q, cal(W)(q)) in {"Have"(v), "Absent", "Refused"(k)}$ observed by pure task $f$. Reusing $(V, R)$ in world $cal(W)'$ is sound iff:
  $ (forall (q, a) in R, med cal(W)'(q) = a) arrow.double.r f(K, cal(W)') = f(K, cal(W)). $
]

== Code Database, Succinct Storage, and Incremental Linking

Blaze's Code DB treats source files on disk as a lossless Git projection over a transactional item-Merkle store with alpha-equivalent canonical identity, so renaming local bindings invalidates zero callers, proofs, or code slots. An in-RAM DBSP-style differential overlay @dbsp sits atop an immutable Daciuk minimal finite-state transducer (1.38~B/key, a 132#sym.times state reduction over an unminimized trie) and homomorphic `LtHash` digests, completing a warm single edit over 10,000 files in 405.3~μs (one FST lookup, two `LtHash` updates, and one drain visit).

Owning the store and transport protocol lets Blaze use compact, zero-copy structures across synchronization, indexing, and reclamation. A rateless invertible Bloom lookup table (IBLT) streams reconciliation symbols so peers decode exact set differences in 0.5~RTT (1.00--1.46#sym.times symbol overhead across 1--5,000 deltas), paired with systematic random linear network coding (RLNC) over $"GF"(2^8)$ (168/168 trials recovered at 30% packet loss). Sealed segments combine homogeneous `RibbonFilter`s over $bb(F)_2$ (8.30--10.37~bits/key, 31% smaller than a practical 12--15~bit/key Bloom filter with zero false negatives), `PtrHash` minimal perfect hashing (2.63~bits/key, zero collisions), `RE-PGM` learned indexes (68~B uniform and 2.5~KB skewed for 100,000 keys), succinct balanced-parentheses trees (2.28~bits/node, 56--84#sym.times smaller than 128--192~bit pointer trees), 4-way interleaved rANS (5.05#sym.times compression), and Partitioned Elias--Fano offsets (3.77~bits/entry). Background reclamation uses three-stream hot/cold `MiDAS` single-pass EOF compaction (`merge_passes == 1`, >10#sym.times lower write amplification than multi-level compaction) and scan-resistant `S3-FIFO` root eviction (8/8 hot roots retained under a scan vs. 0/8 for LRU).

For standalone binaries, Blaze consumes the same position-independent `CodeRecord`s used by the JIT (@sec-runtime) via Zig-style exponentially padded in-place `mmap` incremental linking @kelley2024zig for Mach-O and ELF alongside a `#![no_std]`, zero-`unsafe` parallel linker modeled on `mold` @ueyama2022mold. On Mach-O, unchanged pages remain shared via APFS copy-on-write and the linker re-hashes only dirty 4~KiB pages in `LC_CODE_SIGNATURE`, patching a 1-function edit on a 256-function binary in 16.5~ms median versus 44.4~ms for a full padded link.

== Flat IRs, Non-LLVM Backend, Witness Generics, and Accelerators

Blaze's front end is consolidating onto flat Structure-of-Arrays IRs (`ZIR` and two-stage `AIR`, validated across 5,760 deterministic simulation seeds and 225 `#![no_std]` files containing 7,201 items with zero-allocation lowering). A fused $O(1)$ single-pass lint automaton registers 838 Clippy lints and implements 231 (including 100% of `clippy::correctness`), retiring 26 legacy rescans and 4,200 lines of code. Lexing composes pure associative bracket summaries without `unsafe`, while cyclic dataflow uses bit-packed semiring repeated squaring, reducing 64-node cycles from 64 worklist rounds to 6 steps and 128-node cycles from 128 rounds to 7.

In the mid-end and backend, dominator-scoped colored acyclic e-graphs @fallin2023aegraphs propagate branch equalities and ranges with $O(1)$ rollback (−133 net lines, 9.05#sym.times faster than Blaze's previous three-round fixpoint optimizer), paired with unified MemorySSA and a pure-SSA typed machine IR. On AArch64, hardware Top-Byte-Ignore packs tagged-pointer enums (`Result<&u64, &u32>`) from 16~B into 8~B using a single `lsr #56` decode and zero-mask dereferencing.

For the \~98% cold path, a TPDE-inspired single-pass streaming cold selector lowers directly into machine code with zero LIR allocation. On a high-register-pressure fixture, forward reference-counted allocation with immediate last-use freeing reduced spill stores 10#sym.times (788 to 80), spill slots by 65% (81 to 28 vs. Blaze's prior linear-scan fast allocator), and frame bytes by 54% (800~B to 368~B), running 219--254#sym.times faster than the optimizing tier across 86.8% of cold functions in Rust's `std`.

To address the measured 11.0#sym.times monomorphization blowup, Blaze applies Swift-style value witness tables @swift2019abi across `Vec<T>`, extra-inhabitant niched `Option<T>`, and `Result<T, E>` (@fig-witness). Cold instantiations share one compiled polymorphic body through two-instruction trampolines; hot specializations promote atomically to devirtualized native code under profile guidance.

#figure(
  kind: image,
  placement: top,
  fig-witness(),
  caption: [Swift-style witness-table generics with profile-guided tier-up. Cold instantiations share one compiled body via two-instruction trampolines; hot specializations promote atomically to devirtualized native code.],
) <fig-witness>

Because Blaze owns both layout attributes and lowering, the same `#![no_std]` codebase extends cleanly to accelerators. On Apple Silicon CPUs, the backend emits SME2 `ZA` matrix tiles (`FMOPA`, `BFMOPA`, `SMOPA`, `UMOPA`). For GPUs, `crates/gpu` implements a zero-`unsafe` CuTe coordinate layout algebra @cute (`CuteLayout`, `TvLayout`, XOR `Swizzle`) with static `ConflictFreeProof` tokens certifying shared-memory bank-conflict freedom, TileLang-style three-stage layout inference @tilelang, linear `AsyncCopyToken` DMA handles, and automatic differentiation—targeting Metal 2.4/4.1 (`cooperative_tensor`), WGSL, SPIR-V 1.6, PTX 8.4/8.7, live Metal ray tracing, and Apple ANE MIL over `IOSurface`, exercised internally by `#![no_std]` UI, rendering, and CAD applications.

// ============================================================================
// 4. STANDARD LIBRARY
// ============================================================================
= Standard Library Co-Design (`bstd`) <sec-bstd>

Standard `std` assumes an ambient global heap, ambient filesystem and clock access, and lowest-common-denominator `libc` wrappers. Owning `#![no_std]` `bstd` (enforced across 159 capability-clean workspace crates) lets Blaze align the library layer directly with the language's capability model and the host kernel's native interfaces.

Platform drivers speak directly to optimal OS primitives with zero `libc` shims: Linux `io_uring`, `AF_XDP`, and `mlx5`; macOS `kqueue`, APFS clonefiles, and Metal; Windows IOCP and WHPX; and bare-metal NVMe rings. All core logic—storage engines, compression codecs, network protocols, and parsers—is structured as pure sans-IO state machines that accept explicit capabilities for allocation, clocks, randomness, and I/O. Because no ambient authority exists inside a core, the exact same code executes unchanged against production kernel queues or Blaze's deterministic simulator (@sec-runtime).

The same typed core drives dual developer surfaces: structured non-terminal interfaces (`blaze-api`, REPL, RPC, MCP, and typed table outputs) for automated agents and IDEs alongside native terminal tools (`blaze-shell`, `blaze-vt`, `blaze-vim`) for human inspection, eliminating brittle text scraping while preserving interactive ergonomics.

// ============================================================================
// 5. SANDBOXED RUNTIME
// ============================================================================
= Sandboxed Runtime and Verification <sec-runtime>

== Lazy JIT Execution and Profile-Guided Tier-Up

Interactive runs execute through an in-process lazy JIT that maps position-independent `CodeRecord`s into dual-mapped W⊕X memory behind one indirect slot word per function, compiling only the small fraction of functions actually reached and retiring superseded bodies via thread epochs. Unchanged reruns map warm code images straight from the OS page cache, while `--bundle` packages the same records into a self-contained JIT executable. Context-sensitive `BPG3` profiles merge as a commutative, associative, idempotent join-semilattice, and signed shared profile seeding supplies hot specialization weights from prior CI or release runs before local warm-up.

== Three-Tier Native Confinement and Deterministic Instruction Fuel

Executing untrusted compile-time or generated code typically forces a trade-off between unconfined native binaries and WebAssembly's secondary ISA and linear-memory overhead @haas2017wasm. Blaze matches confinement to authority across three tiers (@fig-confinement) and fails closed whenever a sandbox cannot be established:
- *Tier 0 (Compile-time reflection).* Pure reflection and declarative attributes replace procedural macros with zero external binaries and zero syscalls.
- *Tier 1 (Lean-4-verified AArch64 SFI with deterministic instruction fuel).* Pure-Rust macros, build scripts, tests, and untrusted workloads compile to base-relative AArch64 machine code checked by `blaze-sfi-verify`, a `#![no_std]`, zero-`unsafe` binary verifier mirroring its Lean~4 proof bit-for-bit. Tenant memory is confined to an `x26`-relative slice via LFI `UXTW` addressing @yedidia2024lfi and Monocle Spectre-PHT masking @monocle2025asiaccs with zero `SVC` instructions, yielding native binaries that are 100% relocatable and live-migratable with zero WebAssembly overhead. Tier~1 also reserves register `x27` as *deterministic instruction fuel* (`SUBS x27, x27, #cost; B.LO <trap>` emitting `BRK #0xfe12`, verified against `BinaryVerifier.lean`): tests, procedural macros, and untrusted workloads execute at native speed, cannot hang or depend on noisy wall-clock timeouts, and reproduce deterministically to the exact instruction.
- *Tier 2 (Deterministic hypervisors and provenance).* Shell-out build scripts and C/FFI libraries run inside cross-OS hypervisors (`hvbox`, KVM, WHPX) behind a shared `DeterministicSentry` that traces every file read and miss for cache keys. Prebuilt bundles require keyless OIDC SLSA v1 attestation and post-quantum primitives (`blaze-pqc`).

#figure(
  kind: image,
  scope: "parent",
  placement: top,
  fig-confinement(),
  caption: [Three-tier native confinement. Tier 0 eliminates proc macros via reflection; Tier 1 runs Lean-4-verified base-relative AArch64 SFI with deterministic `x27` instruction fuel and zero WASM; Tier 2 isolates shell-outs and C/FFI in deterministic hypervisors.],
) <fig-confinement>

#formal-block(kind: "Theorem 1", title: "AArch64 SFI Memory, Control-Flow, and Fuel Soundness")[
  For any instruction sequence $W in "u32"^n$ accepted by `blaze-sfi-verify` under policy $pi$ and tenant slice $S = [x_"26", x_"26" + 2^k)$ with reserved registers $R_"pin" = {x_"23", x_"25", x_"26", x_"27", x_"30"}$: (1) $W$ issues zero `SVC` or privileged system writes; (2) no instruction modifies $R_"pin"$ except metered `x27` fuel decrements and verified shadow-stack saves/restores; (3) every effective address lies strictly within $S$; and (4) every indirect branch targets a verified `x23` broker slot or aligned intra-module entry, while every backward edge deducts fuel from `x27` and traps deterministically on underflow.
]

== In-Compiler Proofs and 100% Deterministic Testing

For everyday developers and automated agents, Blaze's vertical co-design pays off most visibly in testing. Conventional test suites fail nondeterministically under load—timing out on slow machines, hanging in infinite loops, re-running unchanged crates, and duplicating gigabytes of build artifacts across parallel worktrees. Blaze eliminates all four failure modes together:
- *Exact-instruction budgets instead of wall-clock timeouts.* Under Tier-1 AArch64 SFI, every test runs against a deterministic `x27` instruction-fuel budget at native speed. An infinite loop or algorithmic blowup traps at the exact same instruction regardless of CPU load or host clock.
- *Single-seed deterministic replay of concurrency and crashes.* Because `bstd` cores accept explicit clocks, randomness, and I/O (@sec-bstd), `blaze-sim` drives concurrent, durable, and crash-recovering code through artificially small capacities and injected storage faults (torn writes, reordered syncs, stale manifests, mid-compaction crashes). Every seed exercises rollovers, evictions, and compactions, and any failure replays bit-for-bit from a single seed, complemented by `blaze-check` DPOR @abdulla2014optimaldpor. Across the workspace, 299 invariants, 51 refinements, and 13 reference models are gated by planted-bug controls verifying that each oracle detects real faults.
- *Edit-proportional test selection and zero duplicated trees.* Because every test records its exact positive and negative reads in the shared self-cleaning CAS (@sec-compiler), `blaze test` re-runs only the $O("edited items")$ tests whose inputs actually changed, while parallel checkouts and CI workers share compiled artifacts without per-worktree `target/` copies.

Alongside deterministic testing, formal assurance follows a proportional 99% / 1% / 0.01% hierarchy. Structural types enforce \~99% of invariants; inline `requires`/`ensures` contracts are discharged by `blaze-verify` (SMT) and an embedded `#![no_std]`, zero-`unsafe` Calculus of Inductive Constructions kernel (`blaze-cert`, emitting externally auditable `.export` certificates) for \~1%; and external Lean~4 specifications cover small zero-TCB checkers (\~0.01%, currently 230 proved theorems with zero `sorry`). Because proofs execute inside the compiler, discharged facts feed `Op::Assume` directly into the backend optimizer so verified code runs faster.

// ============================================================================
// 6. EVALUATION AND IMPLEMENTATION STATUS
// ============================================================================
= Evaluation and Implementation Status <sec-eval>

All measurements in @tab-latency–@tab-fixtures were recorded directly by repository harnesses, benchmark baselines, or continuous-integration runs. For self-hosting, Blaze builds and publishes its Linux ARM64 release binary with zero `rustc` invocations.

== Interactive Latency, Native Code Quality, and Mechanism Fixtures

@tab-latency reports startup, incremental edit, outlining, and package-check timings across Apple Silicon (M5 Max, 18 cores) and a 128-core Linux AArch64 host. A warm no-op check completes in 4.69~ms (only 1.20~ms inside `main`), approaching the 1.81~ms macOS process-spawn floor; a controlled experiment removing 15.7~MB of binary size confirmed that macOS chained dynamic-linker fixups impose a \~2.2~ms per-process floor, motivating persistent REPL/RPC sessions for sub-2~ms queries.

@tab-zstd evaluates Blaze's non-LLVM V3 AArch64 optimizer against `rustc`/LLVM on `blaze-zstd` (21-pass interleaved single P-core medians on unmodified 4.85~MB and 19.39~MB corpora, output bit-identical to `rustc` and RFC~8878). Blaze achieves 0.96--1.01#sym.times of LLVM throughput with zero legacy instruction-selection fallbacks while emitting 14--113 fewer instructions on hot leaf kernels. @tab-fixtures summarizes isolated storage, sync, compiler, and linking measurements with explicit baselines.

#figure(
  scope: "parent",
  placement: top,
  booktable(
    columns: (1.50fr, 1.05fr, 2.35fr),
    align: (left, right, left),
    text-size: 7.9pt,
    header: ([Workload], [Measured Time], [Platform, Memory, and Explicit Baseline]),
    rows: (
      ([Warm no-op check], [*4.69 ms*], [Apple M5 Max (18c), 7.9~MB RSS; +2.88~ms above `/usr/bin/true` (1.81~ms spawn floor)]),
      ([CLI startup (`--version`, 64.2~MB)], [*3.17 ms*], [Apple M5 Max (18c), 4.59~MB RSS; +0.97~ms above 784~KB minimal Rust binary (2.20~ms)]),
      ([1-file edit, 500-submodule crate], [*24.1 ms*], [Apple M5 Max (18c), 34.0~MB RSS; $O(1)$ submodule invalidation]),
      ([1-file edit, `ripgrep` regex crate], [*39.1 ms*], [Apple M5 Max (18c), 40.0~MB RSS (cold RSS: 753~MB)]),
      ([Warm package check], [*29.9 ms*], [128-core Linux AArch64; 4.34#sym.times faster than prior 129.8~ms before `statx` sweep]),
      ([`blaze check -p blaze-cli`], [*0.11 s* / *30.5 s*], [Apple Silicon Mac: warm check / clean-cold check across 7 profiled cold phases]),
      ([Single-thread item outlining], [*1.67 s* / *3.33 s*], [Apple Silicon (1c): 1.53M lines (`library/`) & 2.63M lines (workspace), \~1~μs/line]),
    ),
  ),
  caption: [*Startup, incremental edit, outlining, and package-check latency.* Warm checks approach the macOS process-spawn floor.],
) <tab-latency>

#figure(
  placement: bottom,
  booktable(
    columns: (1.72fr, 0.64fr, 0.68fr, 0.72fr),
    align: (left, right, right, right),
    text-size: 7.8pt,
    header: ([`blaze-zstd` Metric], [Blaze V3], [`rustc`/LLVM], [Ratio / #sym.Delta]),
    rows: (
      ([Compress Fast $-1$ (MB/s)], [*792.6*], [787.4], [*1.007#sym.times*]),
      ([Compress Default $-3$ (MB/s)], [564.6], [588.7], [0.959#sym.times]),
      ([Decompress median (MB/s)], [3,122--3,165], [3,157.5], [0.989--1.002#sym.times]),
      ([Hot leaves (instructions)], [*180--884*], [208--997], [$-14$ to $-113$]),
    ),
  ),
  caption: [*Non-LLVM AArch64 code quality on `blaze-zstd` (Apple M5 Max, 1 P-core, 21-pass medians).* Output is bit-identical to `rustc` with zero legacy fallbacks.],
) <tab-zstd>

#figure(
  scope: "parent",
  placement: top,
  booktable(
    columns: (1.28fr, 1.32fr, 2.50fr),
    align: (left, left, left),
    text-size: 7.8pt,
    header: ([Subsystem], [Workload / Fixture], [Measured Result and Explicit Baseline]),
    rows: (
      ([Rateless IBLT & RLNC], [1--5,000 deltas / 30% packet loss], [1.00--1.46#sym.times symbol overhead over exact delta size; 168/168 RLNC trials recovered]),
      ([`RibbonFilter` & `PtrHash`], [10k--20k keys, 400k negative probes], [8.30 / 10.37~b/key (31% smaller than 12--15~b/key Bloom, 0 FN); 2.63~b/key, 0 collisions]),
      ([`RE-PGM` & BP tree], [100k sorted keys / 50k tree nodes], [68~B uniform & 2.5~KB skewed index (vs. 8--16~B/key B-tree); 2.28~b/node (56--84#sym.times smaller than 128--192~b pointers)]),
      ([rANS, Elias--Fano & FST], [131~KB manifests / 8,192 offsets / paths], [5.05#sym.times compression (25,954~B); 3.77~b/entry; 1.38~B/key vs. 27.5~B raw (132#sym.times fewer FST states)]),
      ([`MiDAS` & `S3-FIFO`], [EOF compaction / hot-root scan], [`merge_passes == 1` (>10#sym.times lower write amp vs. multi-level); 8/8 hot roots retained vs. 0/8 LRU]),
      ([Code DB DBSP overlay], [Warm single edit, 10,000 files], [405.3~μs warm edit vs. 475.3~μs over 100 files ($O(1)$ scaling: 1 FST lookup, 2 `LtHash` ops)]),
      ([TPDE streaming cold isel], [High-pressure fn / 4,292 `std` cold fns], [788 #sym.arrow.r 80 spill stores (10#sym.times vs. no-freeing); 81 #sym.arrow.r 28 slots (−65%) & 800 #sym.arrow.r 368~B frame (−54% vs. prior fast RA); 86.8% real-`std` cold coverage]),
      ([Fast tier & Acyclic e-graph], [3.8k--19k inst fns / 198-inst loop], [52.1 / 150.1~ms vs. 11.42 / 38.08~s opt tier (219--254#sym.times); 77.9 vs. 704.7~ms 3-round fixpoint (9.05#sym.times)]),
      ([Semiring `SpGEMM` & `FactoredTree`], [Cyclic CFGs / 55,360-node AST], [64 #sym.arrow.r 6 and 128 #sym.arrow.r 7 rounds vs. worklist; 472 vs. 1,329~KB (2.81#sym.times) & 2.68#sym.times faster leaf map vs. `Box<Expr>`]),
      ([Incremental & parallel link], [256-fn patch / 8,000-fn 63.4~MiB], [16.5~ms median Mach-O `mmap` patch vs. 44.4~ms full padded link; 1.24--1.72~s vs. 9.07~s single-thread link (5.27--7.32#sym.times)]),
      ([Self-hosting & test runner], [Cold `hello` / workspace / 1,699 tests], [4.1 vs. 35.1~s prior Blaze AOT (8.56#sym.times); 404 vs. 802~s prior front end (1.99#sym.times); 146.5 vs. 975~s & 5.9 vs. 88~GB (6.6#sym.times, −93.3% disk)]),
    ),
  ),
  caption: [*Storage, sync, compiler, and linking measurements with explicit baselines.* Every row reports a directly measured workspace fixture or harness run.],
) <tab-fixtures>

== Implementation Status and Limitations

Blaze is an active system with concrete remaining gaps (@tab-status). Four caveats bound our evaluation. First, startup and `blaze-zstd` results were measured on Apple Silicon (M5 Max), where the AArch64 backend is most mature; x86-64 and Windows MSVC pass cross-compilation checks but lag on streaming cold-path parity. Second, `blaze-zstd` exercises branch- and compute-intensive compression rather than a full SPEC-style suite; broader evaluations on `reth`, `tempo`, and `ripgrep` remain ongoing. Third, storage and linking fixtures reflect their stated distributions, packet-loss rates, and padded layouts. Fourth, full 174-crate cold self-hosted AOT compilation still takes minutes on CI runners until unwind landing pads in the streaming cold selector and full witness-table deployment complete.

#figure(
  scope: "parent",
  placement: bottom,
  booktable(
    columns: (1.15fr, 1.85fr, 2.15fr),
    align: (left, left, left),
    text-size: 7.9pt,
    header: ([Area], [Implemented Today], [Remaining Work and Limitations]),
    rows: (
      ([*Backend & targets*], [Fast and Optimizer tiers live on AArch64; zero `rustc` call sites; self-hosted Linux ARM64 release.], [Wire unwind landing pads into the streaming cold selector (lifting cold `std` coverage from 86.8% toward \~98%); x86-64 and Windows MSVC fast-path parity.]),
      ([*Workspace migration*], [159 `#![no_std]` `bstd`-clean crates; flat `ZIR`/`AIR` verified on 5,760 DST seeds.], [Retire remaining 21 legacy compiler transition switches and migrate the remaining 100 workspace crates off legacy `std`.]),
      ([*Cold self-hosting*], [Single-binary real-`std` AOT builds in 5.21~s; `blaze check -p blaze-cli` in 30.5~s clean cold.], [Bring full 174-crate cold workspace self-hosted AOT under 30~s via unwind-complete cold isel and full witness generics.]),
      ([*Confinement & security*], [Tier-1 Lean-4 AArch64 SFI (`x26` slice, `x27` fuel, 0 `SVC`), capability broker, OIDC SLSA v1 attestation.], [macOS `Hypervisor.framework` remains opt-in pending further anonymous-memory hardening; `Secret<T>` constant-time checking and `blaze-audit` are partial; extend SFI verifier to x86-64 and RISC-V.]),
      ([*Experimental components*], [Core Rust/LLVM/Clang tool pins live; `blaze-c-front`, `pg`, `sqlite`, and `h3` built.], [`blaze-js`, `blaze-compute-quic`, and `blaze-tts` remain experimental; three auxiliary external tool pins remain pending.]),
    ),
  ),
  caption: [*Implementation status and open engineering gaps.* Distinguishes live production subsystems from partial or experimental components.],
) <tab-status>

// ============================================================================
// 7. DISCUSSION, RELATED WORK, AND CONCLUSION
// ============================================================================
= Discussion, Related Work, and Conclusion <sec-discussion>

== Objections and Trade-Offs

*Compatibility and maintenance cost of replacing `rustc`, LLVM, and Cargo.* A skeptical engineer rightly asks whether maintaining an independent front end, borrow checker, non-LLVM backend, linker, and build driver can keep pace with upstream Rust and LLVM across every target architecture. That maintenance cost is real, and Blaze is not yet at full x86-64 or Windows parity (@tab-status). Blaze mitigates it in two ways: continuous differential testing against pinned nightly `rustc` keeps language semantics anchored to an executable oracle, and the three-layer contract (@tab-contract) shrinks backend complexity by letting explicit types and lints own layout and aliasing rather than duplicating decades of C++ heuristic passes.

*Ecosystem fragmentation risk of opt-in extensions and `bstd`.* Introducing linear types, value ranges, contextual allocation, and an alternative standard library risks splitting the Rust ecosystem if downstream libraries are pressured to abandon `std`. Blaze addresses this structurally: standard Rust crates compile unchanged with zero source modifications, extensions activate only behind an opt-in edition, and `bstd` interoperates with `std` inside the same binary. Teams can adopt Blaze purely as a faster, sandboxed builder for standard Rust without adopting a single language extension.

*Why native AArch64 SFI (`x27` fuel) over WebAssembly for sandboxing and deterministic tests?* WebAssembly offers portable binary distribution and mature runtimes, whereas native SFI requires per-ISA verifiers. However, WebAssembly imposes a secondary ISA, a flat linear-memory mismatch with Rust pointers, and runtime marshaling overhead on every proc macro, test, and actor. In a content-addressed compiler, normalized source and IR records are already the portable interchange format; every host executes native machine code regardless. Lean-4-verified base-relative AArch64 SFI runs ordinary Rust at native speed with zero `SVC`, relocatable `x26` slices, and exact `x27` instruction-fuel budgets—at the cost of extending the verifier to x86-64 and RISC-V.

*Cold-start and peak-performance trade-offs of lazy JIT and PGO versus eager AOT.* Compiling functions lazily on first invocation and dispatching cold generics through witness tables introduces first-call latency and indirection that could hurt predictable peak performance. Blaze confines lazy compilation and witness tables strictly to the \~98% cold development and testing path, promotes hot specializations atomically via `BPG3` profiles, and provides eager `--compile-all` and standalone zero-stub AOT binaries whenever deterministic peak latency matters.

*Why build a vertically integrated system now instead of incrementally patching Cargo and `rustc`?* Incremental improvements—such as `rustc` with Cranelift and `mold`, or Salsa-based query caching—deliver real wins without leaving the upstream toolchain. Yet none of them can erase crate-level invalidation across Cargo boundaries, share compiled item records across parallel checkouts via the page cache, feed formal compiler proofs into backend `Op::Assume` nodes, or enforce fail-closed Lean-verified SFI with deterministic instruction fuel by default. Blaze exists to test whether owning all four layers together unlocks properties that horizontal patches cannot reach, while keeping in-compiler proof checking strictly within a small zero-`unsafe` LCF kernel (`blaze-cert`) whose certificates can be audited independently.

== Related Work

Adapton @hammer2014adapton, Salsa @salsa2022, and Build Systems à la Carte @mokhov2018build established demand-driven incremental computation with early cut-off, while Nix @dolstra2004nix and Buck2 @buck2_2023 brought content addressing to package and action builds. Blaze extends read-list-validated content addressing down to individual Rust items and position-independent machine-code functions backed solely by the OS page cache, paired with a DBSP-inspired transactional edit overlay @dbsp.

In code generation and layout, Blaze builds on Cranelift's single-pass acyclic e-graphs @fallin2023aegraphs (avoiding multi-round equality saturation @willsey2021egg), Swift's reabstracted witness tables @swift2019abi, Zig's in-place incremental linking @kelley2024zig, `mold`'s parallel linker @ueyama2022mold, and CuTe and TileLang's coordinate and tile-inference algebras @cute @tilelang while preserving full Rust semantics without LLVM @lattner2004llvm.

For confinement and verification, Native Client @yee2009nacl, WebAssembly @haas2017wasm, LFI @yedidia2024lfi, and Monocle @monocle2025asiaccs define the SFI landscape; CompCert @leroy2009compcert, Alive2 @lopes2021alive2, Verus @lattuada2023verus, Lean~4 @demoura2021lean4, Octagons @mine2006octagon, Size-Change Termination @lee2001sct, and Proof-Carrying Code @necula1997pcc ground verified compilation; and FoundationDB @zhou2021foundationdb, Optimal DPOR @abdulla2014optimaldpor, and linearizability @herlihy1990linearizability ground deterministic simulation. Blaze synthesizes these techniques into one co-designed, fail-closed compiler and runtime.

== Conclusion

Horizontal toolchain layering optimized for an era when authoring compiler and runtime software was scarce. Under high-concurrency CI and automated coding agents, the bottlenecks shift to incremental verification latency, fail-closed confinement of untrusted code, and bit-exact determinism, while lower authoring costs make co-design viable. By co-designing the language, content-addressed compiler, capability standard library, and sandboxed runtime around immutable page-cache records, a three-layer non-LLVM backend, Lean-4-verified AArch64 SFI with deterministic instruction fuel, and in-compiler formal verification, Blaze achieves sub-5~ms warm checks, LLVM-competitive AArch64 code quality on `blaze-zstd`, and self-hosted releases with zero `rustc` invocations.

// ============================================================================
// REFERENCES
// ============================================================================
#v(0.3em)
#set heading(numbering: none)
= References
#set text(size: 8.0pt)
#set par(leading: 0.44em, spacing: 0.24em, first-line-indent: 0pt)
#show bibliography: set grid(row-gutter: 0.26em)
#bibliography("refs.bib", title: none, style: "ieee")
