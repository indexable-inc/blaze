#import "template.typ": paper, booktable, formal-block
#import "figures.typ": fig-pipeline, fig-cas-soundness, fig-confinement, fig-witness, fig-chart-rebuilds, fig-chart-floor, fig-chart-payoffs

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
  doc-date: datetime(year: 2026, month: 12, day: 8),
  venue-note: [
    Indexable, Inc. · #link("https://github.com/indexable-inc/blaze")[github.com/indexable-inc/blaze] · #link("https://ix.dev/blaze")[ix.dev/blaze] · #link("https://ix.dev/blaze/charter")[charter]
  ],
  abstract: [
    Conventional Rust toolchains compose independent horizontal layers—Cargo, `rustc`, LLVM, system linkers, and ambient OS libraries—inheriting crate-level rebuilds, multi-gigabyte `target/` directories, C-oriented backend assumptions, and unsandboxed compile-time execution. High-concurrency CI and automated coding agents amplify these costs, while simultaneously lowering the cost of co-designing the full stack and rewriting callers across API changes. We present *Blaze*, a self-hosted Rust system co-designing four layers across 260 workspace crates with zero `rustc` invocations: (1) an opt-in *language* superset adding linear, range, and error-union types, explicit layouts and capabilities, compile-time reflection, and checked contracts while preserving drop-in compatibility for standard Rust; (2) a content-addressed *compiler* backed by the OS page cache, succinct storage and synchronization, a non-LLVM backend with streaming cold instruction selection, and witness-table generics; (3) a capability-based *standard library* with no ambient OS globals—where allocation, I/O, clocks, and randomness are passed explicitly—built on direct OS interfaces, sans-IO cores, unified code-first tooling, and (unlike drop-in `std`) edition-scoped evolution that deliberately avoids permanent backwards compatibility; and (4) a *sandboxed runtime* unifying lazy JIT execution, profile-guided tier-up, Lean-4-verified AArch64 Software Fault Isolation with deterministic instruction fuel, and fault-injected simulation. Blaze achieves 19--83#sym.times faster one-function incremental rebuilds than Cargo across six open-source repositories, 4.69~ms warm no-op checks, 0.96--1.01#sym.times `rustc`/LLVM throughput on `blaze-zstd`, and self-hosted Linux ARM64 releases.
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

High-concurrency continuous integration and automated coding agents sharpen each of these bottlenecks, because fleets of parallel workers issue hundreds of edits per hour against shared repositories and must treat generated code and third-party build scripts as untrusted inputs. At the same time, coding agents alter two foundational economics of systems engineering: lower authoring costs make co-designing the language, compiler, standard library, and runtime together practical rather than prohibitive, and low-cost mechanical refactoring removes the historic need to freeze early standard-library mistakes behind permanent backwards compatibility—while shifting optimal developer surfaces away from human-oriented GUIs and multi-language glue toward a single unified, typed, code-first core (@sec-packages).

Blaze is governed by two explicit commitments documented in its public #link("https://ix.dev/blaze/charter")[charter]: standard Rust crates compile unchanged and preserve well-defined behavior, while Blaze's extensions remain strictly opt-in; and compile-time execution and builds are hermetic, deterministic, and fail-closed by default, never relaxing isolation or determinism for compile speed. Within those constraints, Blaze resolves engineering trade-offs lexicographically: incremental checks, lints, and selective tests first; cross-worktree and remote reuse second; memory footprint third; cold compile latency fourth; non-blocking storage reclamation fifth; and disk footprint last.

@fig-pipeline illustrates the end-to-end architecture, and @tab-arch maps Blaze's four co-designed layers. The remainder of the paper walks through each layer—the language (@sec-lang), compiler (@sec-compiler), standard library (@sec-packages), and sandboxed runtime (@sec-runtime)—followed by empirical evaluation and limitations (@sec-eval) and discussion and related work (@sec-discussion).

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
      ([*3. Standard Library* (@sec-packages)], [Capability-based standard library (independent of Rust's `std`) with explicit allocation, I/O, clocks, and randomness over direct kernel ABIs (`io_uring`, `AF_XDP`, `mlx5`, `kqueue`, APFS, IOCP, WHPX, NVMe), sans-IO cores, edition-scoped non-backwards-compatible evolution (`blaze codemod`), and dual typed non-terminal (`blaze-api`, REPL, RPC, MCP) and terminal (`blaze-shell`) surfaces.], [Identical logic on production hardware and simulator; zero permanent legacy API drag; one shared code-first core compounding platform and GPU driver fixes.]),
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

Blaze's Code DB treats source files on disk as a lossless Git projection over a transactional item-Merkle store with alpha-equivalent canonical identity, so renaming local bindings invalidates zero callers, proofs, or code slots. An in-RAM DBSP-style differential overlay @dbsp sits atop an immutable Daciuk minimal finite-state transducer (1.38~B/key) and homomorphic `LtHash` digests, completing a warm single edit over 10,000 files in 405.3~μs.

Owning the store and transport protocol lets Blaze replace generic caches with compact, zero-copy structures across synchronization, indexing, and reclamation. A rateless invertible Bloom lookup table (IBLT) streams reconciliation symbols so peers decode exact set differences in 0.5~RTT (1.00--1.46#sym.times symbol overhead across 1--5,000 deltas), paired with systematic random linear network coding (RLNC) over $"GF"(2^8)$ (168/168 trials recovered at 30% packet loss). Sealed segments use homogeneous `RibbonFilter`s over $bb(F)_2$, `PtrHash` minimal perfect hashing, `RE-PGM` learned indexes, succinct balanced-parentheses trees, 4-way interleaved rANS, and Partitioned Elias--Fano offsets (@fig-chart-payoffs). Background reclamation uses three-stream hot/cold `MiDAS` single-pass EOF compaction (>10#sym.times lower write amplification than multi-level compaction) and scan-resistant `S3-FIFO` root eviction (8/8 hot roots retained under a scan vs. 0/8 for LRU).

For standalone binaries, Blaze consumes the same position-independent `CodeRecord`s used by the JIT (@sec-runtime) via Zig-style exponentially padded in-place `mmap` incremental linking @kelley2024zig for Mach-O and ELF alongside a `#![no_std]`, zero-`unsafe` parallel linker modeled on `mold` @ueyama2022mold (5.27--7.32#sym.times faster than single-thread linking). On Mach-O, unchanged pages remain shared via APFS copy-on-write and the linker re-hashes only dirty 4~KiB pages in `LC_CODE_SIGNATURE` (@fig-chart-payoffs).

== Flat IRs, Non-LLVM Backend, Witness Generics, and Accelerators

Blaze's front end is consolidating onto flat Structure-of-Arrays IRs (`ZIR` and two-stage `AIR`, validated across 5,760 deterministic simulation seeds and 225 `#![no_std]` files containing 7,201 items with zero-allocation lowering). A fused $O(1)$ single-pass lint automaton registers 838 Clippy lints and implements 231 (including 100% of `clippy::correctness`), retiring 26 legacy rescans and 4,200 lines of code. Lexing composes pure associative bracket summaries without `unsafe`, while cyclic dataflow uses bit-packed semiring repeated squaring (cutting 64- and 128-node cycles to 6 and 7 steps).

In the mid-end and backend, dominator-scoped colored acyclic e-graphs @fallin2023aegraphs propagate branch equalities and ranges with $O(1)$ rollback (9.05#sym.times faster than Blaze's prior three-round fixpoint optimizer), paired with unified MemorySSA and a pure-SSA typed machine IR. On AArch64, hardware Top-Byte-Ignore packs tagged-pointer enums (`Result<&u64, &u32>`) from 16~B into 8~B using a single `lsr #56` decode and zero-mask dereferencing.

For the \~98% cold path, a TPDE-inspired single-pass streaming cold selector lowers directly into machine code with zero LIR allocation, running 219--254#sym.times faster than the optimizing tier across 86.8% of cold functions in Rust's `std` while cutting spill stores 10#sym.times (@fig-chart-payoffs).

To address the measured 11.0#sym.times monomorphization blowup, Blaze applies Swift-style value witness tables @swift2019abi across `Vec<T>`, extra-inhabitant niched `Option<T>`, and `Result<T, E>` (@fig-witness). Cold instantiations share one compiled polymorphic body through two-instruction trampolines; hot specializations promote atomically to devirtualized native code under profile guidance.

#figure(
  kind: image,
  placement: top,
  fig-witness(),
  caption: [Swift-style witness-table generics with profile-guided tier-up. Cold instantiations share one compiled body via two-instruction trampolines; hot specializations promote atomically to devirtualized native code.],
) <fig-witness>

Because Blaze owns both layout attributes and lowering, the same `runtime`-based codebase extends cleanly to accelerators. On Apple Silicon CPUs, the backend emits SME2 `ZA` matrix tiles (`FMOPA`, `BFMOPA`, `SMOPA`, `UMOPA`). For GPUs, `packages/gpu` implements a zero-`unsafe` CuTe coordinate layout algebra @cute (`CuteLayout`, `TvLayout`, XOR `Swizzle`) with static `ConflictFreeProof` tokens certifying shared-memory bank-conflict freedom, TileLang-style three-stage layout inference @tilelang, linear `AsyncCopyToken` DMA handles, and automatic differentiation—targeting Metal 2.4/4.1 (`cooperative_tensor`), WGSL, SPIR-V 1.6, PTX 8.4/8.7, live Metal ray tracing, and Apple ANE MIL over `IOSurface`, exercised internally by `runtime`-native UI, rendering, and CAD applications.

// ============================================================================
// 4. STANDARD LIBRARY
// ============================================================================
= Standard Library Co-Design <sec-packages>

== Capability-Clean Hardware Interfaces and Sans-IO Cores

Standard Rust `std` assumes an ambient global heap, ambient filesystem and clock access, and lowest-common-denominator `libc` wrappers. Blaze ships its own capability-based standard library—independent of Rust's `std` and already adopted across 159 workspace crates—with no ambient OS globals: allocation, I/O, clocks, and randomness are passed explicitly, aligning the library layer directly with the language's capability model and the host kernel's native interfaces.

Platform drivers speak directly to optimal OS primitives with zero `libc` shims: Linux `io_uring`, `AF_XDP`, and `mlx5`; macOS `kqueue`, APFS clonefiles, and Metal; Windows IOCP and WHPX; and bare-metal NVMe rings. All core logic—storage engines, compression codecs, network protocols, and parsers—is structured as pure sans-IO state machines that accept explicit capabilities for allocation, clocks, randomness, and I/O. Because no ambient authority exists inside a core, the exact same code executes unchanged against production kernel queues or Blaze's deterministic simulator (@sec-runtime), and memory and resource budgets remain explicit end-to-end—a prerequisite on strict hard-ceiling targets without disk swap.

== Designing Without Permanent Backwards Compatibility

Blaze separates compatibility into two distinct regimes. Upstream standard Rust (`std`) crates compile unchanged under pinned-nightly semantics so existing ecosystems run without modification. By contrast, Blaze packages and Blaze's opt-in editions are _deliberately designed never to guarantee permanent backwards compatibility_.

Permanent backwards compatibility in standard libraries and application engines was historically a rational tax paid for _human_ rewrite cost. Once a library or engine shipped a flawed abstraction, updating millions of lines of downstream call sites by hand was prohibitively expensive, so ecosystems froze around early design errors for decades—accumulating deprecated shims, compatibility wrappers, and mutually incompatible paradigms. A well-known illustration of legacy-abstraction coexistence is attempting to bolt a data-oriented core (such as Unity's DOTS) onto a fifteen-year-old object-oriented engine burdened by permanent backwards-compatibility obligations: the difficulty is not that data-oriented design is infeasible, but that two incompatible worlds must fight inside one runtime.

In an LLM-native software engineering workflow, consumer migration cost falls sharply. When coding agents operate over strong static types, structured compiler diagnostics, explicit editions, and syntax-directed transformations (`blaze codemod`), rewriting call sites across a codebase becomes cheap and largely mechanical. Blaze builds this economic shift directly into its packages: rather than immortalizing early abstractions behind permanent shims, the library evolves aggressively across pinned editions, deleting superseded interfaces in whole ports so codebases can converge continuously on the right hardware-floor design with zero legacy drag. Software development thereby shifts from _freeze-and-accumulate_ API stagnation to _compiler-guided continuous evolution_, where editions bound upgrade timing while typed diagnostics and agents make upgrading routine.

== Abstractions vs. Interfaces and the Shared-Core Flywheel

Distinct from legacy-abstraction coexistence is the question of developer interfaces. A common assumption in tooling design is that whatever makes humans efficient makes coding agents efficient. Blaze's standard library and tooling architecture rests on a sharper distinction: that premise holds for _abstractions_ (orthogonal types, explicit effects, compositional data layouts), but fails for _interfaces_.

Traditional application and game engines such as Unity and Unreal were architected around human bandwidth limits—small working memory, visual editors, clickable inspectors, `.prefab`/`.meta` GUID and YAML object graphs, split scripting/systems/shader languages (`C#`/C++/HLSL), and slow domain reloads. Those interfaces accelerate manual human manipulation, yet leave automated agents half-blind whenever application state crosses a GUI, opaque asset, or cross-language boundary. By contrast, a unified, typed, deterministic, code-first substrate places application logic, GPU shaders (`packages/gpu`), UI, layout, and assets in a single language with millisecond incremental checks and headless deterministic verification (@sec-runtime). The same typed core drives dual developer surfaces—structured non-terminal interfaces (`blaze-api`, REPL, RPC, MCP, and typed table outputs) for agents and IDEs alongside native terminal tools (`blaze-shell`, `blaze-vt`, `blaze-vim`) for human inspection—while asset pipelines themselves shift away from proprietary GUI-bound tools toward open interchange formats (`glTF`) and procedural or AI-generated code-driven scenes. Under these conditions, monolithic domain engines can collapse into the compiler and standard library, much as code-first infrastructure displaced manual click-ops.

Consolidating runtime, graphics, and platform layers into one shared core also creates a _compounding flywheel_. Individual application teams should not independently rediscover platform memory hazards—such as iOS Jetsam, which terminates an app instantly with no normal crash handler the moment a split-second spike in combined CPU RAM and Metal GPU textures exceeds the non-swapping per-app ceiling—or maintain per-driver workarounds across Adreno, Mali, Metal, and Intel GPUs. Just as Chromium's ANGLE and Dawn, `wgpu`, Mesa, and MoltenVK matured through broad shared adoption over one graphics layer, dogfooding one `runtime` and GPU compiler allows a field bug to be diagnosed once at the shared layer and encoded permanently as a compiler or backend legalization rule. Nor does a clean-slate core start from zero: documented Adreno, Mali, Metal, and Intel driver quirks in those open-source graphics stacks can be translated upfront into backend legalization passes and regression tests, after which shared dogfooding and a compact hardware test rack convert remaining field failures into permanent compiler rules.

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
- *Single-seed deterministic replay of concurrency and crashes.* Because `runtime` cores accept explicit clocks, randomness, and I/O (@sec-packages), `blaze-sim` drives concurrent, durable, and crash-recovering code through artificially small capacities and injected storage faults (torn writes, reordered syncs, stale manifests, mid-compaction crashes). Every seed exercises rollovers, evictions, and compactions, and any failure replays bit-for-bit from a single seed, complemented by `blaze-check` DPOR @abdulla2014optimaldpor. Across the workspace, 299 invariants, 51 refinements, and 13 reference models are gated by planted-bug controls verifying that each oracle detects real faults.
- *Edit-proportional test selection and zero duplicated trees.* Because every test records its exact positive and negative reads in the shared self-cleaning CAS (@sec-compiler), `blaze test` re-runs only the $O("edited items")$ tests whose inputs actually changed, while parallel checkouts and CI workers share compiled artifacts without per-worktree `target/` copies.

Alongside deterministic testing, formal assurance follows a proportional 99% / 1% / 0.01% hierarchy. Structural types enforce \~99% of invariants; inline `requires`/`ensures` contracts are discharged by `blaze-verify` (SMT) and an embedded `#![no_std]`, zero-`unsafe` Calculus of Inductive Constructions kernel (`blaze-cert`, emitting externally auditable `.export` certificates) for \~1%; and external Lean~4 specifications cover small zero-TCB checkers (\~0.01%, currently 230 proved theorems with zero `sorry`). Because proofs execute inside the compiler, discharged facts feed `Op::Assume` directly into the backend optimizer so verified code runs faster.

// ============================================================================
// 6. EVALUATION AND IMPLEMENTATION STATUS
// ============================================================================
= Evaluation and Implementation Status <sec-eval>

We evaluate Blaze on the metrics that matter most to day-to-day users and automated agents: incremental rebuild speed on real open-source repositories, interactive latency relative to the OS process-spawn floor, disk and test-suite footprint, and native AArch64 code quality relative to `rustc`/LLVM. All numbers were measured directly by repository harnesses, benchmark baselines, or continuous-integration runs. For self-hosting, Blaze builds and publishes its Linux ARM64 release binary with zero `rustc` invocations.

== Real-World Incremental Rebuilds and Spawn-Floor Latency

@fig-chart-rebuilds compares Cargo and Blaze on the same one-function incremental edit across six open-source Rust projects (`bevy`, `bun`, `nushell`, `helix`, `just`, and `ripgrep`) at pinned commits on a 16-core Linux AArch64 host (both warm, same linker, median of 5 edits). Replacing crate-level invalidation with item-granular records cuts rebuild latency by *19#sym.times to 83#sym.times*—from 22.8~s to 884~ms on `bevy` and from 6.84~s to 82~ms on `helix`.

#figure(
  kind: image,
  scope: "parent",
  placement: top,
  fig-chart-rebuilds(),
  caption: [Incremental rebuild latency for the same one-function edit across six open-source Rust projects at pinned commits (Linux AArch64, 16 cores, both warm, same linker, median of 5 edits). Item-granular reuse delivers 19--83#sym.times speedups over Cargo.],
) <fig-chart-rebuilds>

@fig-chart-floor zooms into Blaze's interactive latency on Apple Silicon (M5 Max, 18 cores) against the 1.81~ms macOS `/usr/bin/true` process-spawn floor. A warm no-op check completes in 4.69~ms (7.9~MB RSS, only 1.20~ms inside `main`), and single-file edits on a 500-submodule crate and `ripgrep` finish in 24.1~ms and 39.1~ms. A controlled experiment removing 15.7~MB of binary size confirmed that macOS chained dynamic-linker fixups impose a \~2.2~ms per-process floor, explaining why sub-2~ms queries use persistent REPL/RPC sessions. On the full `blaze-cli` package, `blaze check -p blaze-cli` takes 0.11~s warm and 30.5~s clean cold (on a 128-core Linux AArch64 server, warm package checks dropped from 129.8~ms to 29.9~ms via `statx` sweeps; single-threaded item outlining runs at \~1~μs/line).

#figure(
  kind: image,
  placement: top,
  fig-chart-floor(),
  caption: [Interactive latency on Apple M5 Max relative to the macOS `/usr/bin/true` spawn floor (1.81~ms, dotted vertical line) on a logarithmic scale. Warm no-op checks sit within 2.88~ms of OS process spawn.],
) <fig-chart-floor>

== Footprint, Code Quality, and Compact Storage

@fig-chart-payoffs summarizes three cross-layer payoffs:
- *Disk, test suite, and cold codegen (@fig-chart-payoffs a).* Consolidating 1,699 identical integration test cases onto shared records cut disk usage by 93.3% (88~GB to 5.9~GB) and runtime by 6.6#sym.times (975~s to 146.5~s). Zig-style in-place `mmap` patching reduced a 1-function Mach-O relink on a 256-function binary from 44.4~ms to 16.5~ms, and TPDE forward refcount allocation cut high-pressure cold spill stores 10#sym.times (788 to 80; spill slots −65%, frame −54%).
- *Non-LLVM AArch64 code quality (@fig-chart-payoffs b).* On `blaze-zstd` (Apple M5 Max, 1 P-core, 21-pass interleaved medians on 4.85~MB and 19.39~MB corpora), Blaze's V3 optimizer produces output bit-identical to `rustc` and RFC~8878 while matching LLVM `-O3` within 0.96--1.01#sym.times (792.6 vs. 787.4~MB/s fast compress; 564.6 vs. 588.7~MB/s default compress; 3,122--3,165 vs. 3,157.5~MB/s decompress) with zero legacy instruction-selection fallbacks and 14--113 fewer instructions on hot leaf kernels.
- *Compact CAS indexes (@fig-chart-payoffs c).* Zero-copy segment metadata shrinks negative-lookup filters from 12--15~b/key (practical Bloom) to 8.30~b/key (`RibbonFilter`, 0.4% empirical FP, zero false negatives), slot lookup to 2.63~b/key (`PtrHash`, zero collisions), and file item trees to 2.28~b/node (succinct balanced-parentheses tree, 56--84#sym.times smaller than 128--192~bit pointers).

#figure(
  kind: image,
  scope: "parent",
  placement: bottom,
  fig-chart-payoffs(),
  caption: [Systems co-design payoffs across (a) test footprint, incremental Mach-O linking, and cold-tier spills; (b) `blaze-zstd` AArch64 throughput relative to `rustc`/LLVM `-O3` (dotted line = 1.00#sym.times); and (c) CAS index density in bits per entry.],
) <fig-chart-payoffs>

== Implementation Status and Limitations

Blaze is an active system with concrete remaining gaps (@tab-status). Four caveats bound our evaluation. First, startup and `blaze-zstd` results were measured on Apple Silicon (M5 Max), where the AArch64 backend is most mature; x86-64 and Windows MSVC pass cross-compilation checks but lag on streaming cold-path parity. Second, `blaze-zstd` exercises branch- and compute-intensive compression rather than a full SPEC-style suite; broader full-binary evaluations on `reth`, `tempo`, and `ripgrep` remain ongoing. Third, the six-project rebuild scoreboard reflects pinned commits on 16-core Linux AArch64 with warm caches and a shared linker, while mechanism fixtures reflect their stated inputs and layouts. Fourth, full 174-crate cold self-hosted AOT compilation still takes minutes on CI runners until unwind landing pads in the streaming cold selector and full witness-table deployment complete.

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
      ([*Workspace migration*], [159 workspace crates on Blaze packages (independent of Rust's `std`); flat `ZIR`/`AIR` verified on 5,760 DST seeds.], [Retire remaining 21 legacy compiler transition switches and migrate the remaining 100 workspace crates off legacy `std`.]),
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

*Ecosystem fragmentation and migration churn from non-backwards-compatible Blaze packages.* Introducing opt-in language extensions and a standard library that intentionally refuses permanent backwards compatibility raises two legitimate concerns: splitting the Rust ecosystem and imposing recurring upgrade churn. Blaze contains both risks structurally. Upstream standard Rust crates compile unchanged with zero source modifications, Blaze packages interoperate with `std` inside the same binary, and breaking package changes are always gated behind explicit pinned editions so teams upgrade on their own schedule rather than suffering silent breakage. Because compiler diagnostics, `blaze codemod`, and coding agents automate caller rewrites across edition boundaries, Blaze trades bounded, mechanical migrations for permanent freedom from deprecated shims and dual-paradigm rot—while acknowledging that teams without automated migration workflows still pay real friction when advancing editions, and may adopt Blaze purely as a faster, sandboxed builder for standard Rust.

*Time-horizon trade-off against mature incumbent engines and platform layers.* A pragmatic team shipping a multi-platform mobile game next month cannot wait for a clean-slate standard library and GPU backend to rediscover fifteen years of field quirks: an incumbent engine such as Unity amortizes already-compounded platform fixes immediately, often paired cleanly with a Rust or Blaze server backend. Blaze targets a longer horizon. Incumbent engines optimize for today's human-centric workflows at the cost of permanent backwards-compatibility debt and GUI/GUID/multi-language boundaries that constrain automated agents. Our design hypothesis is that once a clean-slate, non-backwards-compatible, code-first shared core (`runtime` plus GPU compiler) accumulates sufficient driver and platform coverage—seeded by translating legalization rules and tests from open-source graphics stacks (@sec-packages) and compounded through dogfooding and hardware test racks—its higher agent leverage and zero legacy drag will enable faster iteration than GUI-first stacks over the 2027+ horizon, a hypothesis that remains to be validated on production multi-platform workloads.

*Why native AArch64 SFI (`x27` fuel) over WebAssembly for sandboxing and deterministic tests?* WebAssembly offers portable binary distribution and mature runtimes, whereas native SFI requires per-ISA verifiers. However, WebAssembly imposes a secondary ISA, a flat linear-memory mismatch with Rust pointers, and runtime marshaling overhead on every proc macro, test, and actor. In a content-addressed compiler, normalized source and IR records are already the portable interchange format; every host executes native machine code regardless. Lean-4-verified base-relative AArch64 SFI runs ordinary Rust at native speed with zero `SVC`, relocatable `x26` slices, and exact `x27` instruction-fuel budgets—at the cost of extending the verifier to x86-64 and RISC-V.

*Cold-start and peak-performance trade-offs of lazy JIT and PGO versus eager AOT.* Compiling functions lazily on first invocation and dispatching cold generics through witness tables introduces first-call latency and indirection that could hurt predictable peak performance. Blaze confines lazy compilation and witness tables strictly to the \~98% cold development and testing path, promotes hot specializations atomically via `BPG3` profiles, and provides eager `--compile-all` and standalone zero-stub AOT binaries whenever deterministic peak latency matters.

*Why build a vertically integrated system now instead of incrementally patching Cargo and `rustc`?* Incremental improvements—such as `rustc` with Cranelift and `mold`, or Salsa-based query caching—deliver real wins without leaving the upstream toolchain. Yet none of them can erase crate-level invalidation across Cargo boundaries, share compiled item records across parallel checkouts via the page cache, feed formal compiler proofs into backend `Op::Assume` nodes, or enforce fail-closed Lean-verified SFI with deterministic instruction fuel by default. Blaze exists to test whether owning all four layers together unlocks properties that horizontal patches cannot reach, while keeping in-compiler proof checking strictly within a small zero-`unsafe` LCF kernel (`blaze-cert`) whose certificates can be audited independently.

== Related Work

Adapton @hammer2014adapton, Salsa @salsa2022, and Build Systems à la Carte @mokhov2018build established demand-driven incremental computation with early cut-off, while Nix @dolstra2004nix and Buck2 @buck2_2023 brought content addressing to package and action builds. Blaze extends read-list-validated content addressing down to individual Rust items and position-independent machine-code functions backed solely by the OS page cache, paired with a DBSP-inspired transactional edit overlay @dbsp.

In code generation and layout, Blaze builds on Cranelift's single-pass acyclic e-graphs @fallin2023aegraphs (avoiding multi-round equality saturation @willsey2021egg), Swift's reabstracted witness tables @swift2019abi, Zig's in-place incremental linking @kelley2024zig, `mold`'s parallel linker @ueyama2022mold, and CuTe and TileLang's coordinate and tile-inference algebras @cute @tilelang while preserving full Rust semantics without LLVM @lattner2004llvm.

For confinement and verification, Native Client @yee2009nacl, WebAssembly @haas2017wasm, LFI @yedidia2024lfi, and Monocle @monocle2025asiaccs define the SFI landscape; CompCert @leroy2009compcert, Alive2 @lopes2021alive2, Verus @lattuada2023verus, Lean~4 @demoura2021lean4, Octagons @mine2006octagon, Size-Change Termination @lee2001sct, and Proof-Carrying Code @necula1997pcc ground verified compilation; and FoundationDB @zhou2021foundationdb, Optimal DPOR @abdulla2014optimaldpor, and linearizability @herlihy1990linearizability ground deterministic simulation. Blaze synthesizes these techniques into one co-designed, fail-closed compiler and runtime.

== Conclusion

Horizontal toolchain layering and permanent API freezes optimized for an era when authoring compiler software and migrating downstream callers by hand were both prohibitively expensive. Under high-concurrency CI and automated coding agents, the bottlenecks shift to incremental verification latency, fail-closed confinement of untrusted code, bit-exact determinism, and unified code-first interfaces—while low-cost mechanical refactoring allows Blaze packages to shed legacy abstractions across editions and compound platform and GPU driver fixes inside one shared core. By co-designing the language, content-addressed compiler, evolving capability standard library, and sandboxed runtime around immutable page-cache records, a three-layer non-LLVM backend, Lean-4-verified AArch64 SFI with deterministic instruction fuel, and in-compiler formal verification, Blaze achieves 19--83#sym.times faster incremental rebuilds than Cargo, sub-5~ms warm checks, LLVM-competitive AArch64 code quality on `blaze-zstd`, and self-hosted releases with zero `rustc` invocations.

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
