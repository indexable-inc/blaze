#import "template.typ": paper, booktable, formal-block
#import "figures.typ": fig-pipeline, fig-cas-soundness, fig-confinement, fig-witness

#show: paper.with(
  eyebrow: [Technical Monograph · Design & Architecture],
  title: [Blaze: Owning the Full Rust Stack in the LLM Era],
  subtitle: [Core Tenets, Charter Principles, and Vertical Co-Design of a Rust Compiler and Runtime],
  authors: ((
    name: "Andrew Gazelka",
    affiliation: "Indexable, Inc.",
    email: "andrew@ix.dev",
    website: "https://ix.dev/blaze",
  ),),
  date: "December 7, 2026",
  venue-note: "Indexable, Inc. · indexable-inc/blaze · Charter & Lean 4 specification at ix.dev/blaze/charter",
  show-toc: false,
  abstract: [
    Frontier AI labs now run thousands of parallel coding agents, RL rollout environments, and autonomous verification loops—exposing the limits of toolchains assembled when software was expensive. Stacking Cargo, `rustc`, LLVM, system linkers, and ambient OS libraries forces C and C++ assumptions onto Rust: crate-level rebuilds, duplicated 100~GB `target/` directories, flaky wall-clock test timeouts, and unsandboxed build scripts and procedural macros. In the LLM era, both sides of that bargain flip: agent fleets require millisecond verified feedback, fail-closed containment of untrusted generated code, and bit-exact determinism, while cheaper software makes owning every vertical seam practical. We present *Blaze*, a charter-governed, self-hosted Rust compiler, capability standard library (`bstd`), non-LLVM silicon backend, Lean-verified native sandbox, and formal verifier spanning 260 crates (3.8M lines of Rust) with zero `rustc` invocations. Directly verified results include 4.69~ms warm no-op checks, 0.11~s warm and 30.5~s clean-cold `blaze check -p blaze-cli`, 405.3~μs Code DB edits over 10,000 files, 0.96--1.01#sym.times `rustc`/LLVM throughput on `blaze-zstd`, and the pure-Blaze Linux ARM64 canary `v0.20261206.0`.
  ],
)

// ============================================================================
// 1. INTRODUCTION
// ============================================================================
= Software Is Cheap: Why Own the Whole Stack Now?

For decades, systems toolchains followed an economic truism: writing and maintaining compilers, linkers, standard libraries, and sandboxes was prohibitively expensive, so every language reused as many existing horizontal layers as possible. Rust gained a strong type system and a vibrant ecosystem by stacking Cargo on top of `rustc`, `rustc` on top of LLVM @lattner2004llvm, LLVM on top of system linkers, and `std` on top of ambient POSIX and `libc` interfaces.

That horizontal composition carried five structural costs that no wrapper can erase:
- *Crate-granular invalidation and volatile state.* Rebuilding whole crates tied to local checkout paths turns one-line edits into cascading recompilations, multi-second link steps, and 100~GB `target/` directories duplicated across every checkout or agent worktree.
- *Optimizing cold code and multiplying generics.* Roughly 98% of functions built during development and testing are cold, yet every function passes through heavyweight optimization and eager monomorphization—expanding Blaze's own 70,925 source bodies into 781,591 monomorphized instances (an 11.0#sym.times blowup).
- *Ambient OS authority.* Implicit global heaps, clocks, randomness, filesystems, and network sockets tangle business logic with host state, obstructing both security isolation and deterministic simulation testing @zhou2021foundationdb.
- *Unconfined compile-time execution.* Procedural macros and `build.rs` scripts run as arbitrary native binaries with full developer credentials, breaking build hermeticity and turning every dependency into a supply-chain hazard.
- *The two-language cliff.* Dynamic languages such as Python offer instant edit--run loops, but scaling a prototype to bare-metal speed, concurrency, or accelerators still forces a rewrite in C++, CUDA, or Rust.

== What Flips in the LLM Era—and Why Frontier Agent Fleets Need a New Substrate

Autonomous coding agents and large-scale reinforcement learning from verifiable rewards (RLVR) invert both halves of the horizontal bargain at once. First, *the operational bottleneck moves from writing code to verifying and containing it* across thousands of concurrent sandboxes:
- *Rollout and feedback latency.* When thousands of parallel agents propose edits on shared repositories, duplicating gigabytes of crate caches and waiting tens of seconds per `cargo check` dominates GPU and compute economics.
- *Fail-closed containment of untrusted code.* Generated patches, third-party dependencies, `build.rs` scripts, and procedural macros are untrusted inputs by definition; heavy VM spin-up hurts loop speed, while WebAssembly breaks native Rust and adds a permanent ISA tax.
- *Bit-exact determinism and un-hangable execution.* Flaky wall-clock timeouts, hung infinite loops in generated code, and ambient host state corrupt RL reward signals and turn evaluation regressions into irreproducible noise.
- *High-bandwidth machine-checkable oracles.* Dynamic languages defer errors to runtime tests, forcing expensive probabilistic retries; agents converge dramatically faster when types, capabilities, linters, and proof checkers reject defective code statically in milliseconds and expose structured APIs instead of brittle shell text.
- *One stack across infrastructure and accelerators.* Frontier engineering spans high-throughput Rust services and custom GPU/matrix kernels (PTX, Metal, SME2, neural accelerators), where hand-written CUDA and Python glue reintroduce the two-language cliff.

Second, *what is feasible changes*: when agents can continuously hill-climb against objective ground-truth oracles—differential fuzzers against pinned Rust, deterministic simulators, formal proof checkers, and hardware-floor benchmarks—software becomes cheap enough that owning every vertical seam is no longer hubris. It is the cleanest way to solve verification latency, security, determinism, and hardware efficiency together.

#formal-block(kind: "Core Thesis", title: "Vertical Co-Design Around Content-Addressed Items")[
  Own every seam that governs feedback latency, security, determinism, and hardware efficiency. Make every build, check, test, and proof artifact a deterministic function of normalized item content and recorded reads, shared in place through the OS page cache, executed through one unified machine-code format under fail-closed native confinement.
]

== Goals and Lexicographic Trade-Off Order

Blaze aims to deliver *Python-class interactive velocity* alongside *Rust-class safety, bit-exact determinism, fail-closed security, and hardware-floor performance*—from one language spanning CPUs, SIMD/SME2, GPUs, neural accelerators, and bare metal. Whenever engineering trade-offs arise, Blaze resolves them under an explicit lexicographic order:
1. *Incremental checks, lints, and selective tests* (large crates, post-reboot cold caches, parallel agent worktrees);
2. *Remote, peer, and cross-worktree reuse* (sharing identical content-addressed records across checkouts and machines);
3. *Memory footprint* (live worker bump frames plus read-only mapped records, with zero in-process daemon caches);
4. *Cold compile latency* (lazy JIT, streaming cold codegen, witness generics, and barrier-free scheduling);
5. *Non-blocking reclamation* (background segment compaction that never stalls an active build);
6. *Disk footprint* (content deduplication across checkouts and compressed sealed segments).

One invariant overrides the entire hierarchy: *security, isolation, and determinism are never bypassed to buy compile speed*. @fig-pipeline summarizes the resulting end-to-end architecture.

#figure(
  kind: image,
  fig-pipeline(),
  caption: [End-to-end Blaze architecture. Normalized item keys drive pure, demand-driven queries over immutable records read straight from the OS page cache. Lazy JIT execution and standalone AOT export share one non-LLVM backend split across a streaming cold path and an optimizing hot path.],
) <fig-pipeline>

// ============================================================================
// 2. CORE TENETS AND CHARTER PRINCIPLES
// ============================================================================
= Core Tenets and Charter Principles

Rather than treating architectural principles as informal prose that drifts over time, Blaze is governed by a concise, public *Charter* (`https://ix.dev/blaze/charter`) maintained in both prose and a formal Lean~4 specification; where the two diverge, the Lean~4 specification governs. Five technical tenets and one governance commitment define what Blaze is building and what it refuses to compromise (@tab-charter).

== Compatibility First, Opt-In Evolution

Valid standard Rust crates must build with Blaze and preserve their well-defined behavior across active editions, `std`, and existing packages without modification. Whenever a stricter check, new language feature, or capability API conflicts with standard Rust, it is strictly *opt-in* and interoperates with standard Rust and `std` inside the same program. Crucially, while standard Rust compatibility is preserved, Blaze's opt-in features and capability standard library (`bstd`) are *not* frozen for backwards compatibility: when a cleaner design emerges, automated migration (`blaze codemod`) updates callers in one whole port without breaking standard Rust crates.

== Mechanical Guarantees Over Human Trust—at Zero Runtime Cost

Where a property can be checked mechanically—through types, capabilities, static analyses, formal proofs, or deterministic tests—Blaze prefers machine-checked guarantees over conventions, comments, or code review, whether the author is a human or an AI agent. Every required annotation must enforce a checked guarantee (zero ceremony for its own sake), and language semantics are defined by an explicit public specification and executable verification suite. Equally important, static checks and formal proofs must impose *zero runtime overhead* in release builds—and in Blaze, verified proofs feed directly into the optimizer so verified code runs *faster*.

== Edit-Proportional Builds, Hardware-Ceiling Code, One Substrate Language

Compile work must scale with the semantic scope of an edit, not the size of the repository, targeting sub-second interactive feedback on routine changes. Release builds target the performance ceiling of the underlying hardware substrate; when clean, explicit high-level code fails to reach the hardware floor, Blaze treats the gap as a compiler defect rather than an excuse for brittle workarounds. Finally, *one language* targets every compute substrate—CPUs, vector/matrix engines, GPUs, neural accelerators, and bare metal—eliminating the fracture between host Rust, C++, CUDA, and scripting wrappers.

== Security, Fail-Closed Sandboxing, and Bit-Exact Determinism

Security and determinism are first-class architectural invariants, not afterthoughts bolted onto a legacy toolchain. In Blaze's libraries and opt-in edition, capabilities and side effects are explicit rather than ambient (`fn main(out: Out, dir: Dir<ReadOnly>)`). All compile-time code execution—build scripts, procedural macros, and comptime evaluators—runs *sandboxed and deterministically by default*. If a sandbox cannot be established, Blaze *fails closed* rather than silently falling back to unsandboxed host execution; wider host access requires explicit opt-in. Builds are hermetic by default: identical declared inputs produce identical outputs independent of host paths, clocks, or machine state, and neither isolation nor determinism is ever relaxed for speed.

== Open, Forkable, Sybil-Resistant Governance

To keep vertical integration trustworthy over the long term, Blaze's charter establishes an OSI open-source codebase with a publicly archived, cryptographically signed governance record independent of any single host. One lead steward preserves architectural coherence, advised and bounded by a public core of active subsystem maintainers governed on a one-natural-person-one-vote basis (preventing automated or Sybil capture), with explicit supermajority amendment, succession, and removal procedures encoded in Lean~4.

#figure(
  booktable(
    columns: (1.25fr, 1.85fr, 2.10fr),
    align: (left, left, left),
    text-size: 8.6pt,
    header: ([Charter Pillar], [Binding Principle], [Architectural Realization in Blaze]),
    rows: (
      ([*§1--2 Compatibility & Opt-In Evolution*], [Standard Rust crates build unchanged; opt-in additions interoperate with `std` and evolve via automated migration.], [Pinned-nightly Rust semantics by default; opt-in capabilities, linear types, ranges, error unions, `bstd`, and `blaze codemod`.]),
      ([*§3 Mechanical Verification*], [Prefer machine-checked guarantees over human trust; no unverified ceremony; zero runtime proof overhead.], [Types (\~99%), `requires`/`ensures` + `blaze-verify` + in-process CIC kernel (`blaze-cert`), 230 Lean~4 theorems, proofs feeding `Op::Assume`.]),
      ([*§4 Performance & Substrates*], [Compile time scales with edit scope; release code hits hardware ceiling; one language across all compute substrates.], [Item-granular CAS, lazy JIT, streaming cold selector, witness generics, non-LLVM AArch64/SME2 backend, `#![no_std]` GPU/ANE stack.]),
      ([*§5 Security, Isolation & Determinism*], [Explicit authority; fail-closed default sandboxing for compile-time & untrusted code; hermetic builds never traded for speed.], [Zero-LCD `bstd`, Tier-0 reflection, Tier-1 Lean-4 AArch64 SFI (`x26` slice, `x27` instruction gas, 0 `SVC`), Tier-2 hypervisors, `blaze-sim` DST.]),
      ([*§6--8 Open Governance*], [OSI open source, forkable, signed host-independent ledger, natural-person core maintainers, Lean~4 authoritative text.], [Public repository (`indexable-inc/blaze`), formal `charter.lean`, verifiable OIDC SLSA v1 release attestations.]),
    ),
  ),
  caption: [*Blaze Charter principles and their architectural realization.* Each clause in `ix.dev/blaze/charter` maps directly to enforced compiler, runtime, and storage invariants.],
) <tab-charter>

// ============================================================================
// 3. VERTICAL CO-DESIGN IN ARCHITECTURE
// ============================================================================
= Vertical Co-Design in Architecture

Owning every layer pays off precisely at the seams where independent tools cannot cooperate. Blaze's architecture centers on three vertical co-design payoffs: unifying compilation with caching, succinct storage, and linking (§3.1); co-designing language features, intermediate representations, and silicon backends for Rust rather than C/LLVM (§3.2); and uniting the standard library, fail-closed native sandbox, and formal verifier inside one deterministic runtime (§3.3).

== Co-Design I: Compiler, Cache, Succinct Storage, and Linker

*Item-granular, page-cache-only reuse.* When an agent edits one function, the natural unit of work is the *item*, not the crate. Blaze lowers every front-end, lint, proof, and codegen step into a pure query that emits an immutable, byte-aligned record stored in append-only content-addressed segments. Small records read directly into a worker's bump frame; large arrays map read-only via `mmap`. The operating-system page cache is the sole cache—there is no daemon heap to bloat RAM or evaporate on reboot, and no persistent reverse dependency graph to maintain. Because keys never embed checkout paths, timestamps, or host state, parallel agent worktrees share every record automatically, and the exact same recorded reads power selective test re-execution.

*Read-addressed cache soundness.* Hashing an item together with all reachable callees causes harmless signature edits to cascade through Rust's glob-imported preludes and trait impls. Blaze separates the pre-work key $K$ (normalized, item-relative token content plus producer digest) from the sealed read list $R$ of every query observed during evaluation—including *negative reads* such as absent impls or unresolved names (@fig-cas-soundness). Reformatting, comments, and line shifts leave $K$ unchanged; conditional-compilation probes become Boolean Decision Diagram atoms checked in a single pass across configurations; and link-time optimization replaces batch barriers with barrier-free Kahn forward-wake scheduling prioritized by Longest Processing Time critical-path weights.

#figure(
  kind: image,
  fig-cas-soundness(),
  caption: [Read-addressed caching. Pre-work key $K$ locates a candidate record; verifying that every positive and negative answer in its sealed read list $R$ still holds guarantees exact reuse via `mmap`.],
) <fig-cas-soundness>

#formal-block(kind: "Invariant", title: "Read-Addressed Cache Soundness")[
  Let $K$ be a length-prefixed, kind-tagged pre-work key over trivia-free normalized tokens and compiler producer identity, and let $R$ record every query--answer pair $(q, cal(W)(q)) in {"Have"(v), "Absent", "Refused"(k)}$ observed by pure task $f$. Reuse across worlds $cal(W), cal(W)'$ is sound iff:
  $ (forall (q, a) in R, med cal(W)'(q) = a) arrow.double.r f(K, cal(W)') = f(K, cal(W)). $
]

*Transactional edit overlays and succinct speed-of-light storage.* Blaze's Code DB treats files on disk as a lossless Git projection over a transactional item-Merkle store with alpha-equivalent identity (renaming local bindings invalidates zero callers, proofs, or code slots). An in-RAM DBSP-style differential overlay @dbsp sits atop an immutable Daciuk minimal finite-state transducer (1.38~B/key, 132#sym.times fewer trie states) and homomorphic `LtHash` digests, applying a warm single edit over 10,000 files in 405.3~μs (one FST lookup, two `LtHash` ops, one drain visit).

Owning the storage and sync protocol lets Blaze replace generic HTTP/tarball caches with frontier succinct structures:
- *0.5-RTT sync and erasure recovery:* A rateless invertible Bloom lookup table (IBLT) streams reconciliation symbols so receivers decode exact set differences on the first flight (1.00--1.46#sym.times overhead across 1--5,000 deltas), paired with systematic random linear network coding (RLNC) over $"GF"(2^8)$ (168/168 trials recovered at 30% packet loss).
- *Compact read-only segment indexes:* Homogeneous `RibbonFilter`s over $bb(F)_2$ (8.30--10.37~bits/key, 31% smaller than practical Bloom with zero false negatives), `PtrHash` minimal perfect hashing (2.63~bits/key, zero collisions), `RE-PGM` learned indexes (68~B uniform / 2.5~KB skewed for 100,000 keys), succinct balanced-parentheses trees (2.28~bits/node, 56--84#sym.times smaller than pointer trees), 4-way interleaved rANS (5.05#sym.times compression), and Partitioned Elias--Fano offsets (3.77~bits/entry).
- *Single-pass reclamation:* Three-stream hot/cold `MiDAS` compaction merges to EOF in a single pass (`merge_passes == 1`, >10#sym.times lower write amplification), paired with scan-resistant `S3-FIFO` root eviction (retaining 8/8 hot roots under a scan vs. 0/8 for LRU).

*Lazy JIT, Fleet Jump-Start, and in-place incremental linking.* Interactive execution pulls position-independent `CodeRecord`s lazily into dual-mapped W⊕X slots—compiling only the small fraction of functions a run actually touches—while `--bundle` packages the same records into a self-contained JIT executable. Context-sensitive `BPG3` profiles merge as an order-independent join-semilattice, and signed Fleet Jump-Start seeds hot specializations before the first local run. For standalone executables, Blaze uses the exact same `CodeRecord`s with Zig-style in-place `mmap` incremental linking @kelley2024zig (16.5~ms median Mach-O patch on a 256-function binary, re-hashing only dirty 4~KiB code-signature pages and publishing atomically via APFS copy-on-write) alongside mold-style parallel linking @ueyama2022mold (5.27--7.32#sym.times speedup).

== Co-Design II: Language, Rust-Native IR, and Silicon Backends

LLVM is an extraordinary C/C++ compiler, but its IR erases Rust's richer layout, aliasing, and effect semantics before optimization begins, forcing expensive heuristic analyses to rediscover them. Blaze replaces backend guesswork with an explicit *three-layer contract* (@tab-contract).

#figure(
  booktable(
    columns: (1.15fr, 1.80fr, 2.25fr),
    align: (left, left, left),
    text-size: 8.8pt,
    header: ([Layer], [Owned Responsibility], [Compiler and Language Mechanism]),
    rows: (
      ([*1. Author & Lints*], [Memory layout, explicit capabilities, effects, complexity, and constant-time secrecy.], [Declarative `#[repr(soa)]`/`#[repr(wire)]`, capabilities, effect rows, check-time lints, and PGO diagnostics.]),
      ([*2. Functional Erasure*], [Zero-cost removal of high-level composition, iterators, closures, and state machines.], [Defunctionalization, inlining, scalar replacement, pure-call GVN, stream fusion, bounds-check hoisting, tail calls.]),
      ([*3. Silicon Optimizer*], [Hardware lowering: instruction selection, register allocation, SIMD/SME2 width, scheduling, layout.], [Colored acyclic e-graphs, MemorySSA, pure-SSA machine IR, macro-op fusion, NEON/SVE/SME2/AVX2, Ext-TSP @newell2020exttsp.]),
    ),
  ),
  caption: [*Blaze's three-layer compiler contract.* Authors and check-time lints lock intent explicitly in types; functional lowering erases abstraction deterministically; the optimizer focuses strictly on silicon.],
) <tab-contract>

*Opt-in language superpowers without ceremony.* Ordinary Rust compiles unchanged. In Blaze's opt-in edition, a program's signature states its authority cleanly (`fn main(out: Out, dir: Dir<ReadOnly>)`), while contextual regions provide zero-stored-allocator containers whose bump-arena teardown elides to zero instructions. Opt-in *linear types* prevent silently dropping transactions or DMA handles; *value ranges* (`u32 is 0..=100`) carry checked bounds in the type; *error unions* (`ErrA | ErrB`) express failure sets directly; and *direct-style actors* (`.do`, passive non-cancelling `wait_any`) eliminate shared locks and destructive `select!` cancellation bugs. Compile-time reflection (`#[blaze::reflect]` + `inline for`) replaces procedural macros altogether—powering SoCal's recursive `FactoredTree` structure-of-arrays layout (2.81#sym.times less memory and 2.68#sym.times faster leaf mapping than boxed trees). On AArch64, hardware Top-Byte-Ignore packs tagged-pointer enums (`Result<&u64, &u32>`) from 16~B into 8~B with a single `lsr #56` tag decode and zero-mask dereferencing.

*Rust-native 2-IR, fused lints, fast cold codegen, and witness generics.* Blaze's front end is moving onto flat Structure-of-Arrays `ZIR` and two-stage `AIR` (verified across 5,760 deterministic simulation seeds and 225 `#![no_std]` files / 7,201 items, streaming with zero allocation through `AirToSink`). A fused $O(1)$ single-pass lint automaton registers 838 Clippy lints and implements 231 (including 100% of `clippy::correctness`), deleting 26 legacy rescans and 4,200 lines. Lexing composes pure associative `StackMonoid` summaries with zero `unsafe`, while cyclic dataflow uses bit-packed semiring `SpGEMM` repeated squaring—collapsing 64 rounds to 6 steps and 128 rounds to 7.

In the backend, dominator-scoped colored acyclic e-graphs @fallin2023aegraphs propagate branch equalities and ranges with $O(1)$ rollback (−133 net lines, 9.05#sym.times faster than Blaze's prior fixpoint optimizer), paired with unified MemorySSA. For the \~98% cold path, a TPDE-inspired single-pass `DirectFastIselSink` streams directly into machine code with zero LIR allocation, cutting spill stores 10#sym.times (788 to 80), spill slots by 65%, and frame bytes by 54% while running 219--254#sym.times faster than the optimizing tier across 86.8% of cold real-`std` functions. To break the 11.0#sym.times monomorphization blowup, Swift-style value witness tables @swift2019abi share one cold compiled body across `Vec<T>`, niched `Option<T>`, and `Result<T, E>`, promoting hot contexts atomically to devirtualized native code via `BPG3` profiles (@fig-witness).

#figure(
  kind: image,
  fig-witness(),
  caption: [Swift-style witness-table generics with profile-guided tier-up. Cold instantiations share one compiled body via two-instruction trampolines; hot specializations promote atomically to devirtualized native code.],
) <fig-witness>

*One language from CPU SME2 to GPUs, Apple ANE, CAD, and UI.* Co-design extends directly to accelerators. Apple Silicon CPU lowering emits SME2 `ZA` matrix tiles (`FMOPA`, `BFMOPA`, `SMOPA`, `UMOPA`). The `#![no_std]`, zero-`unsafe` GPU stack in `crates/gpu` implements CuTe coordinate layout algebra @cute (`CuteLayout`, `TvLayout`, XOR `Swizzle`) with static `ConflictFreeProof` tokens certifying shared-memory bank-conflict freedom, TileLang-style three-stage layout inference @tilelang synthesizing GPU shared tiles and CPU AoSoA/SME2 layouts, linear `AsyncCopyToken` DMA handles, symbolic and reverse-mode GPU automatic differentiation, and Slug GPU vector fonts. Backends target Metal 2.4/4.1 (`cooperative_tensor`), WGSL, SPIR-V 1.6, PTX 8.4/8.7 (with hot-reload deltas), live Metal hardware ray tracing (BLAS/TLAS), and Apple ANE MIL over `IOSurface`—dogfooded across `#![no_std]` UI, PBR, Flecs Harness, and CAD applications.

== Co-Design III: Standard Library, Fail-Closed Native Sandbox, and Proofs

*Zero-LCD `bstd` and dual LLM-first surfaces.* Because Blaze owns its `#![no_std]` standard library (`bstd`, enforced across 159 capability-clean crates), it discards lowest-common-denominator POSIX and `libc` wrappers in favor of direct native kernel interfaces—Linux `io_uring`, `AF_XDP`, and `mlx5`; macOS `kqueue`, APFS clonefiles, and Metal; Windows IOCP and WHPX; and bare-metal NVMe—all driven by pure sans-IO state machines that execute identically on real hardware or inside Blaze's simulator. One typed core serves both non-terminal agent interfaces (`blaze-api`, REPL, RPC, MCP, structured tables) and native terminal tools (`blaze-shell`, `blaze-vt`, `blaze-vim`), avoiding fragile Bash text parsing without sacrificing human ergonomics.

*Three-tier fail-closed native confinement and deterministic instruction "gas".* Running untrusted compile-time or agent-authored code usually forces a choice between unconfined execution and WebAssembly's secondary ISA overhead @haas2017wasm. Blaze matches confinement strictly to required authority (@fig-confinement):
- *Tier 0 (Compile-time reflection):* Pure reflection and declarative attributes replace procedural macros altogether—zero binaries, zero syscalls.
- *Tier 1 (Lean-4-verified AArch64 SFI with deterministic instruction "gas"):* Pure-Rust macros, build scripts, tests, and untrusted agent code compile to base-relative AArch64 machine code checked by a `#![no_std]`, zero-`unsafe` binary verifier (`blaze-sfi-verify`) mirroring its Lean~4 proof bit-for-bit. Tenant memory stays strictly inside the `x26`-relative slice via LFI `UXTW` masking @yedidia2024lfi and Monocle Spectre-PHT mitigation @monocle2025asiaccs with zero `SVC` instructions, making native binaries 100% relocatable and live-migratable with *zero WebAssembly*. Crucially, Tier~1 reserves register `x27` as *deterministic instruction gas* (`SUBS x27, x27, #cost; B.LO <trap>` emitting `BRK #0xfe12`, verified against `BinaryVerifier.lean`): for RL rollouts, CI, and untrusted code execution, tests and proc macros run at native speed, can *never hang or depend on noisy wall-clock timeouts*, and reproduce deterministically to the exact instruction.
- *Tier 2 (Deterministic hypervisors & provenance):* Shell-out build scripts and C/FFI libraries run inside cross-OS hypervisors (`hvbox`, KVM, WHPX) driving one shared `DeterministicSentry` that traces every read and miss for cache keys and fails closed if confinement cannot be established. Prebuilt bundles require keyless OIDC SLSA v1 provenance and post-quantum primitives (`blaze-pqc`).

#figure(
  kind: image,
  fig-confinement(),
  caption: [Three-tier native confinement. Tier 0 eliminates proc macros via reflection; Tier 1 runs verified base-relative AArch64 SFI with deterministic `x27` instruction gas and zero WASM; Tier 2 isolates shell-outs and C/FFI in deterministic hypervisors.],
) <fig-confinement>

#formal-block(kind: "Theorem 1", title: "AArch64 SFI Memory, Control-Flow, and Fuel Soundness")[
  For any instruction sequence $W in "u32"^n$ accepted by `blaze-sfi-verify` under policy $pi$ and tenant slice $S = [x_"26", x_"26" + 2^k)$ with reserved registers $R_"pin" = {x_"23", x_"25", x_"26", x_"27", x_"30"}$: (1) $W$ issues zero `SVC` or privileged system writes; (2) no instruction modifies $R_"pin"$ except metered `x27` fuel decrements and verified shadow-stack saves/restores; (3) every effective address lies strictly within $S$; and (4) every indirect branch targets a verified `x23` broker slot or aligned intra-module entry, while every backward edge deducts fuel from `x27` and traps deterministically on underflow.
]

*Proofs that accelerate code, backed by hostile simulation.* Formal assurance follows a proportional 99% / 1% / 0.01% hierarchy: structural types enforce \~99% of invariants; inline `requires`/`ensures` contracts are discharged by `blaze-verify` (SMT) and an embedded `#![no_std]`, zero-`unsafe` Calculus of Inductive Constructions kernel (`blaze-cert`, emitting independently auditable `.export` certificates) for \~1%; and external Lean~4 specifications cover tiny zero-TCB checkers (\~0.01%, currently 230 proved theorems with zero `sorry`). Because proofs live inside the compiler, discharged facts feed `Op::Assume` directly into the optimizer—eliminating redundant bounds and null checks so verified code runs *faster*.

Proofs complement rather than replace empirical stress testing. Every concurrent, durable, or crash-recovering subsystem is tested under `blaze-sim` with *hostile tiny capacities* and `StorageFaultSwarm` fault injection (torn writes, reordered syncs, stale manifests, mid-GC crashes)—forcing *every* seed across rollovers, splits, evictions, and compactions while replaying any failure deterministically from one seed—alongside `blaze-check` DPOR @abdulla2014optimaldpor. The workspace invariant ledger tracks 299 invariants, 51 refinements, and 13 reference models, each paired with a planted-bug control proving the oracle fails when invariants are violated.

// ============================================================================
// 4. CAPABILITY ATLAS, EMPIRICAL EVALUATION & RADICAL HONESTY
// ============================================================================
= Capability Atlas, Evaluation, and Radical Honesty

To separate shipped reality from work in progress, @tab-atlas maps Blaze's seven verified workspace domains (260 crates, 3.8M lines of Rust, zero `rustc` call sites), explicitly marking *Built*, *Partial*, and *Experimental* (*Exp.*) components.

#figure(
  booktable(
    columns: (1.35fr, 3.85fr),
    align: (left, left),
    text-size: 8.3pt,
    header: ([Domain], [Verified Capabilities and Status Markers]),
    rows: (
      ([*1. Language & Opt-In Superpowers*], [Drop-in standard Rust + opt-in linear types, value ranges (`u32 is 0..=100`), error unions (`A | B`), explicit capabilities (`using`, lexical regions, 0-inst `DropWith`), `#[blaze::reflect]` + `inline for` + SoCal `FactoredTree` SoA, `#[repr(soa)]`/`#[repr(wire)]`, direct-style actors (`.do`, passive `wait_any`), ARM64 TBI 8~B tagged enums, `requires`/`ensures` + `blaze-verify`, `Secret<T>` constant-time/DIT (*Partial*).]),
      ([*2. Front End, 2-IR & Introspection*], [Flat SoA `ZIR`/`AIR`/`BpTree`, `blaze-code-db` DBSP incremental overlay, `WorkspaceScopes`/`ImplShelf`, 231 single-pass $O(1)$ fused `rustc` + Clippy lints (838 registered, 100% `clippy::correctness`), `blaze codemod`/`query`/`inspect`/`why`/`prof`/`top`/`ci`, hermetic C parser `blaze-c-front` (*Built*).]),
      ([*3. Optimizer, Backend, JIT/PGO & Linker*], [Colored e-graphs (`ScopedCtxEq`), semiring `SpGEMM`, MemorySSA, TPDE `DirectFastIselSink`, Swift VWT witness generics, Apple Silicon CPU SME2 (`FMOPA`/`BFMOPA`/`SMOPA`/`UMOPA` `ZA` tiles), lazy JIT + `CodeRecord`s + `--bundle`, `BPG3` context-sensitive PGO + Fleet Jump-Start, Zig-style `mmap` incremental linker, `blaze-js` (*Exp.*).]),
      ([*4. CAS, Succinct Math & Sync*], [Self-cleaning shared CAS across worktrees, `MiDAS` hot/cold 1-pass EOF compaction + `S3-FIFO`, rateless IBLT 0.5-RTT sync, systematic $"GF"(2^8)$ RLNC, `RibbonFilter`, `PtrHash`, `LtHash`, 4-way rANS, Elias--Fano, Daciuk FST, `RE-PGM`, BP tree, zero-trust LAN `blaze peer`, `#![no_std]` `blaze-zstd`/`deflate`/`bzip2`, `blaze-compute-quic` (*Exp.*).]),
      ([*5. CPU to GPU, ANE, CAD & UI*], [`crates/gpu` CuTe `CuteLayout`/`Swizzle`/`ConflictFreeProof` + TileLang inference + symbolic/reverse-mode GPU AD + Slug vector fonts; `blaze-gpu-emit` (Metal 2.4/4.1 `cooperative_tensor`, WGSL, SPIR-V 1.6, PTX 8.4/8.7) + hot-reload deltas; `blaze-silicon` live Metal + Apple ANE MIL over `IOSurface` + hardware RT BLAS/TLAS; `#![no_std]` apps (`blaze-ui`/`blaze-pbr`/Flecs Harness, `blaze-cad*`, `blaze-tts` *Exp.*).]),
      ([*6. Confinement, Security & Proofs*], [Tier-0 comptime reflection, Tier-1 Lean-4-verified AArch64 SFI (`blaze-sfi-verify`, 0 `SVC`, `x26` slice, `x27` fuel metering), Tier-2 deterministic hypervisors (`hvbox`/KVM/WHPX `DeterministicSentry`), OIDC SLSA v1 attestation, `blaze-pqc`, `blaze-audit` (*Partial*), `blaze-verify` VC/SMT + `blaze-cert` CIC kernel + 230 Lean~4 theorems, `blaze-sim` hostile tiny-cap + `StorageFaultSwarm` DST + `blaze-check` DPOR.]),
      ([*7. Zero-LCD `bstd` & Surfaces*], [Zero-LCD `bstd` + `blaze-sys`, dual LLM-first non-terminal (`blaze-api`, `blaze-repl`, `rpc`, `mcp`, `tab`, `report`, `screen`) + native terminal (`blaze-sh`, `blaze-shell`, `blaze-vt`, `blaze-vim`), declarative `blaze-env` (`env`/`home`/`os`), `#![no_std]` `blaze-git`, `blaze-sql`/`pg` (*Built*)/`sqlite` (*Built*)/`arrow-ipc`/`parquet`, `blaze-http`/`h1`/`h2`/`h3` (*Built*), `blaze-ecs`, `blaze-search`/`ctx`/`algebra`/`fmt`.]),
    ),
  ),
  caption: [*The 7-Domain Blaze Capability Atlas.* A complete map of Blaze's verified workspace subsystems with explicit maturity tags.],
) <tab-atlas>

== Directly Verified Measurements

Every number in @tab-latency–@tab-fixtures comes directly from repository harnesses, benchmark baselines, or continuous-integration runs. On self-hosting, the pure-Blaze Linux ARM64 canary `v0.20261206.0` built and published to Cloudflare R2 with *zero* `rustc` invocations.

#figure(
  booktable(
    columns: (1.55fr, 1.15fr, 2.20fr),
    align: (left, right, left),
    text-size: 8.7pt,
    header: ([Workload], [Measured Time], [Platform & Hardware Floor Context]),
    rows: (
      ([Warm no-op check], [*4.69 ms*], [Apple M5 Max (18c), 7.9~MB RSS; within 2.88~ms of `/usr/bin/true` (1.81~ms OS spawn floor)]),
      ([CLI startup (`--version`)], [*3.17 ms*], [Apple M5 Max (18c), 4.59~MB RSS; +0.97~ms above 784~KB minimal Rust binary]),
      ([1-file edit, 500-submodule crate], [*24.1 ms*], [Apple M5 Max (18c), 34.0~MB RSS; $O(1)$ submodule dirtying]),
      ([1-file edit, `ripgrep` regex crate], [*39.1 ms*], [Apple M5 Max (18c), 40.0~MB RSS; multi-crate workspace incremental check]),
      ([Warm package check], [*29.9 ms*], [128-core Linux AArch64 (down from 129.8~ms; 4.34#sym.times faster via `statx`)]),
      ([`blaze check -p blaze-cli`], [*0.11 s* / *30.5 s*], [Apple Silicon Mac: warm / clean cold (profiled across 7 cold-check phase buckets)]),
      ([Single-thread item outlining], [*1.67 s* / *3.33 s*], [Apple Silicon (1c): 1.53M LOC (`library/`) & 2.63M LOC (workspace), \~1~μs/line]),
    ),
  ),
  caption: [*Startup, incremental edit, outlining, and package-check latency.* Warm checks approach the macOS process-spawn floor; sub-2~ms feedback requires persistent REPL/RPC sessions rather than binary trimming.],
) <tab-latency>

#figure(
  booktable(
    columns: (1.85fr, 0.95fr, 0.95fr, 0.85fr),
    align: (left, right, right, right),
    text-size: 8.7pt,
    header: ([`blaze-zstd` Benchmark / Leaf Metric], [Blaze V3 (`opt`)], [`rustc` (LLVM)], [Ratio / #sym.Delta]),
    rows: (
      ([Compress Fast level $-1$ (MB/s)], [*792.6*], [787.4], [*1.007#sym.times*]),
      ([Compress Default level $-3$ (MB/s)], [564.6], [588.7], [0.959#sym.times]),
      ([Decompress median range (MB/s)], [3,121.8--3,164.5], [3,157.5], [0.989--1.002#sym.times]),
      ([Hot LZ77 / FSE / decode leaves (insts)], [*180--884*], [208--997], [$-14$ to $-113$]),
    ),
  ),
  caption: [*Non-LLVM AArch64 code quality on `blaze-zstd` (Apple M5 Max, 1 P-core, 21-pass interleaved medians).* Outputs are bit-identical to `rustc` and RFC~8878, matching LLVM within 0.96--1.01#sym.times with zero legacy fallbacks.],
) <tab-zstd>

#figure(
  booktable(
    columns: (1.35fr, 1.40fr, 2.35fr),
    align: (left, left, left),
    text-size: 8.5pt,
    header: ([Subsystem], [Fixture / Scale], [Directly Measured Result]),
    rows: (
      ([Rateless IBLT & RLNC], [1--5,000 deltas / 30% packet loss], [1.00--1.46#sym.times symbol overhead; 168/168 RLNC trials recovered]),
      ([`RibbonFilter` & `PtrHash`], [10k--20k keys, 400k negative probes], [8.30 / 10.37~b/key (31% smaller than Bloom, 0 FN); 2.63~b/key, 0 collisions]),
      ([`RE-PGM` & BP tree], [100k sorted keys / 50k tree nodes], [68~B uniform & 2.5~KB skewed index; 2.28~b/node (56--84#sym.times smaller)]),
      ([rANS, Elias--Fano & FST], [Manifests / 8,192 offsets / paths], [5.05#sym.times compression; 3.77~b/entry; 1.38~B/key (132#sym.times fewer FST states)]),
      ([`MiDAS` & `S3-FIFO`], [EOF compaction / hot-root scan], [`merge_passes == 1` (>10#sym.times lower write amp); 8/8 retained vs. 0/8 LRU]),
      ([Code DB DBSP overlay], [Warm single edit over 10,000 files], [405.3~μs warm latency (1 FST lookup, 2 `LtHash` ops, 1 drain visit)]),
      ([TPDE `DirectFastIselSink`], [High register pressure / real `std`], [788 #sym.arrow.r 80 spill stores (10#sym.times), −65% slots, −54% frame; 86.8% cold coverage]),
      ([Fast tier & Acyclic e-graph], [3.8k--19k inst fns / 198-inst loop], [219--254#sym.times faster than opt tier; 9.05#sym.times faster than 3-round fixpoint]),
      ([Semiring `SpGEMM` & `FactoredTree`], [Cyclic CFGs / 55,360-node AST], [64 #sym.arrow.r 6 and 128 #sym.arrow.r 7 steps; 2.81#sym.times less memory, 2.68#sym.times faster leaf map]),
      ([Incremental & parallel link], [256-fn patch / 8,000-fn 63.4~MiB], [16.5~ms median Mach-O `mmap` patch (vs. 44.4~ms); 5.27--7.32#sym.times parallel link]),
      ([Self-hosting & test runner], [Cold `hello` / workspace / 1,699 tests], [35.1 #sym.arrow.r 4.1~s (8.56#sym.times); 802 #sym.arrow.r 404~s (1.99#sym.times); 6.6#sym.times faster, −93.3% disk]),
    ),
  ),
  caption: [*Selected storage, sync, compiler, and linking measurements.* Every entry reflects a directly verified workspace fixture or harness run.],
) <tab-fixtures>

== Radical Honesty: Today vs. Coming Next

Owning a 3.8M-line vertical stack is an active engineering campaign, and credibility requires stating what is unfinished as plainly as what works (@tab-status).

#figure(
  booktable(
    columns: (1.20fr, 1.85fr, 2.15fr),
    align: (left, left, left),
    text-size: 8.6pt,
    header: ([Area], [Today / Live], [Partial / Coming Next]),
    rows: (
      ([*Backend & targets*], [Fast and Optimizer tiers live on AArch64; zero `rustc` call sites; Linux ARM64 self-hosted canary.], [Unwind landing pads in `DirectFastIselSink` (lifting cold `std` coverage from 86.8% toward \~98%); full x86-64 and Windows MSVC fast-path parity.]),
      ([*Workspace migration*], [159 `#![no_std]` `bstd`-clean crates; 2-IR (`ZIR`/`AIR`) verified across 5,760 DST seeds.], [Retire remaining 21 active replacement switches (`tools/switches.txt`) and migrate the remaining 100 legacy-`std` crates.]),
      ([*Cold self-hosting*], [Single-binary real-`std` AOT builds in 5.21~s; `blaze check -p blaze-cli` in 30.5~s clean cold.], [Drive full 174-crate cold workspace self-hosted AOT under 30~s via full witness generics and unwind-complete cold selection.]),
      ([*Confinement & security*], [Tier-1 Lean-4 AArch64 SFI (`x26`/`x27` gas, 0 `SVC`), capability broker, OIDC SLSA v1 attestation.], [macOS `Hypervisor.framework` execution gated behind explicit opt-in pending further anonymous-memory hardening; `Secret<T>` and `blaze-audit` (*Partial*).]),
      ([*Experimental & pins*], [Core Rust, LLVM, and Clang pins live; `blaze-c-front`, `pg`, `sqlite`, `h3` built.], [`blaze-js`, `blaze-compute-quic`, and `blaze-tts` remain experimental (*Exp.*); three JSON pins (CEF, C front end, base tools) remain pending.]),
    ),
  ),
  caption: [*Shipping reality versus open engineering work.* Counts and statuses match `agents/LIVE_REALITY.md`.],
) <tab-status>

// ============================================================================
// 5. TRADE-OFFS, RELATED WORK & CONCLUSION
// ============================================================================
= Trade-Offs, Related Work, and Conclusion

== Principal Trade-Offs and Counterarguments

*Ecosystem compatibility vs. opt-in evolution.* Adding capabilities, linear types, and `bstd` risks fragmenting Rust if extensions become mandatory. Blaze prevents fragmentation by Charter: standard Rust crates compile unchanged with zero source edits, while opt-in features stay strictly gated and interoperable inside the same binary—turning Blaze into a live proving ground rather than a fork.

*Vertical ownership vs. "Not Invented Here."* Rebuilding mature tools is wasteful when it preserves the same leaky boundaries. Blaze owns a layer only where crossing the boundary unlocks something neither side can achieve alone: item-granular page-cache reuse, a unified JIT and incremental-linking record format, proofs feeding `Op::Assume`, and Lean-verified native SFI with instruction gas. In the LLM era, maintaining clean `#![no_std]` Rust against tight oracles costs far less than fighting opaque C/C++ black boxes.

*Why leave Python?* Python won prototyping through instant feedback, not dynamic typing. That convenience carries two compounding costs for AI agents: weak runtime oracles that force probabilistic trial-and-error, and the rewrite cliff when prototypes hit latency, memory, or GPU walls. Item-granular caching, lazy JIT, and typed REPL/MCP interfaces deliver Python's interactive loop atop Rust's static oracle and bare-metal performance.

*Lazy JIT and witness predictability.* Lazy compilation and witness dispatch introduce cold-start overhead on first execution. Blaze confines both to the \~98% cold development path, promotes hot specializations atomically via `BPG3` profiles, and provides eager `--compile-all` and standalone zero-stub AOT export whenever predictable tail latency is required.

*Native AArch64 SFI and Code DB vs. WebAssembly and Git.* Portable WebAssembly pays a permanent secondary-ISA and marshaling tax, while plain Git tracks text rather than semantic items. In a content-addressed compiler, normalized source and IR records are the portable interchange format; hosts execute native code anyway. Lean-verified AArch64 SFI runs ordinary Rust at native speed with deterministic `x27` fuel and zero WASM, while the Code DB exports losslessly to standard Git packfiles. Extending SFI verification to x86-64 and RISC-V remains active work.

*In-compiler proof TCB discipline.* Embedding SMT solvers and proof search inside a compiler must not inflate the Trusted Computing Base. Blaze follows strict LCF discipline: all search heuristics are untrusted, only the small zero-`unsafe` `blaze-cert` CIC kernel and Lean-verified binary checker sit inside the TCB, and every theorem exports a standalone certificate auditable externally—always paired with hostile `blaze-sim` deterministic simulation.

== Related Work

Adapton @hammer2014adapton, Salsa @salsa2022, and Build Systems à la Carte @mokhov2018build established demand-driven incremental computation with early cut-off, while Nix @dolstra2004nix and Buck2 @buck2_2023 brought content addressing to package and action builds. Blaze pushes read-list-validated content addressing down to individual Rust items and machine-code functions backed solely by the OS page cache, adding a DBSP-inspired transactional edit overlay @dbsp.

In backend design, Blaze builds on Cranelift's single-pass acyclic e-graphs @fallin2023aegraphs (avoiding multi-round equality saturation @willsey2021egg), Swift's reabstracted witness tables @swift2019abi, Zig's in-place incremental linking @kelley2024zig, `mold`'s parallel linker architecture @ueyama2022mold, and CuTe and TileLang's coordinate and tile-inference algebras @cute @tilelang—while keeping full Rust semantics without LLVM @lattner2004llvm.

For confinement and assurance, Native Client @yee2009nacl, WebAssembly @haas2017wasm, LFI @yedidia2024lfi, and Monocle @monocle2025asiaccs define the SFI design space; CompCert @leroy2009compcert, Alive2 @lopes2021alive2, Verus @lattuada2023verus, Lean~4 @demoura2021lean4, Octagons @mine2006octagon, Size-Change Termination @lee2001sct, and Proof-Carrying Code @necula1997pcc define verified compilation; and FoundationDB @zhou2021foundationdb alongside Optimal DPOR @abdulla2014optimaldpor and linearizability @herlihy1990linearizability ground deterministic simulation. Blaze synthesizes these into one fail-closed, deterministic compiler and runtime.

== Threats to Validity and Conclusion

*Threats to validity.* Warm startup and `blaze-zstd` results were measured on Apple Silicon (M5 Max), where Blaze's AArch64 backend is most mature; x86-64 and Windows MSVC pass cross-checks but lag on cold fast-path parity. `blaze-zstd` exercises branch- and compute-heavy compression rather than a full SPEC-style suite, and storage/linking fixtures reflect their stated distributions, loss rates, and padded layouts. Finally, 21 replacement switches, 100 legacy-`std` crates, and macOS hypervisor opt-in hardening remain open work.

*Conclusion.* Horizontal toolchain layering was an adaptation to expensive human code. In the LLM era, AI agents need millisecond verified feedback, fail-closed security, and exact determinism—and software is finally cheap enough to co-design the entire Rust stack around those guarantees. By uniting item-granular page-cache compilation, succinct storage, a Rust-native silicon backend from CPU SME2 to GPUs and Apple ANE, Lean-verified AArch64 SFI with deterministic instruction gas, and in-compiler formal proofs under a formal Charter, Blaze demonstrates that owning every seam makes the whole system both simpler and faster—already delivering sub-5~ms warm checks, LLVM-competitive AArch64 throughput, and 100% `rustc`-free self-hosted releases.

// ============================================================================
// REFERENCES
// ============================================================================
#v(0.3em)
#set heading(numbering: none)
= References
#set text(size: 6.9pt)
#set par(leading: 0.38em, spacing: 0.18em, first-line-indent: 0pt)
#show bibliography: set grid(row-gutter: 0.18em)
#columns(2, gutter: 14pt)[
  #bibliography("refs.bib", title: none, style: "ieee")
]
