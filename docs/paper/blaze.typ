#import "template.typ": paper, booktable, formal-block, objection, infrule, status-tag
#import "figures.typ": fig-pipeline, fig-cas-soundness, fig-confinement, fig-witness

#show: paper.with(
  eyebrow: [Technical Monograph · Architecture Reference],
  title: [Blaze: Content-Addressed, Item-Granular Rust Compilation with Unified Capability Allocation and Lean-Verified Native Confinement],
  subtitle: [The Best of Interactive Velocity and Hardware-Floor Rust for the LLM Era],
  authors: (
    (name: "Blaze Systems Group", affiliation: "Indexable, Inc."),
  ),
  date: "December 2026 · Canonical Reference (v0.20261206.0)",
  venue-note: "Canonical Technical Architecture Reference · indexable-inc/blaze · All metrics directly verified against repository harnesses.",
  abstract: [
    Blaze compiles Rust at item granularity over a transactional code database and a succinct content-addressed store. Flat front-end IRs, fused lint dispatch, and a streaming cold selector shorten the path from an edit to native code. The capability-based standard library extends to a `#![no_std]` GPU layout and scheduling algebra, while native confinement adds deterministic instruction fuel to the Lean-verified AArch64 SFI model.

    Software engineering has long rested on two unspoken premises: that programmers must choose between the interactive velocity of dynamic languages like Python and the bare-metal speed and safety of compiled languages like Rust, and that building on third-party toolchains, C libraries, and vendor black boxes is always wiser than owning the stack. Both premises were rational when human engineering bandwidth was the scarce resource; as Large Language Models (LLMs) assume responsibility for authoring, refactoring, and verifying systems software at machine speed, both invert completely. When autonomous agents can hill-climb relentlessly against hardware-floor benchmarks, differential fuzzers, deterministic simulators, and formal proof kernels, *the binding bottleneck ceases to be writing code—it becomes waiting on third-party vendors, upstream committees, backward-compatibility politics, and opaque cross-layer seams*. An ideal substrate for LLM-authored systems must deliver *Python-class edit-to-run velocity* together with *Rust-class zero-cost performance, strict safety guarantees, and full auditability*—holding as a first-class invariant that whenever clean, high-level code fails to reach the hardware floor, the compiler itself has a bug.

    We present *Blaze*, a vertically integrated, self-hosted Rust compiler, strict backward-compatible language superset, capability-based standard library (`bstd`), non-LLVM optimizing backend, and three-tier confinement runtime spanning 260 workspace crates (3.8M lines of Rust) with zero invocations of `rustc`. Blaze unifies five architectural pillars around one principle—*every build artifact is a pure, deterministic function of normalized content, read in place from the operating-system page cache*: (1) demand-driven, item-granular compilation keyed by normalized token digests and validated by sealed positive and negative read lists over a transactional code database; (2) explicit capability allocation with lexical regions and zero-instruction bump teardown, replacing ambient global heaps and stored-allocator container proliferation; (3) one unified JIT and AOT non-LLVM pipeline combining deforested cold instruction selection, single-pass acyclic e-graph optimization, backwards linear-scan register allocation, and Swift-style witness-table generics with profile-guided monomorphic tier-up; (4) three-tier native confinement pairing compile-time reflection with Lean-4-verified base-relative AArch64 Software Fault Isolation (zero WebAssembly) and deterministic hypervisors; and (5) integrated formal verification combining 230 Lean-4 theorems, an in-process Calculus of Inductive Constructions proof kernel, and shrinking deterministic simulation.

    On Apple Silicon, `blaze check -p blaze-cli` takes 0.11 s warm and 30.5 s clean cold. Separate fixtures measure 405.3 μs for a warm Code DB edit over 10,000 files and 16.5 ms median for an incremental Mach-O patch on a 256-function executable. Native AArch64 throughput on `blaze-zstd` remains within 0.96–1.01#sym.times of `rustc` and LLVM. The Linux ARM64 canary `v0.20261206.0` self-hosted with zero `rustc` invocations.
  ],
)

// ============================================================================
// 1. INTRODUCTION
// ============================================================================
= Introduction

Systems programming has historically forced engineers to choose between two incompatible worlds. Scripting languages such as Python provide an immediate feedback loop—edit a line, execute milliseconds later—at the price of runtime interpretation overhead, weak static invariants, and a painful "two-language cliff" whenever prototypes must be rewritten in C++ or Rust for production. Compiled systems languages such as Rust provide memory safety and bare-metal speed, yet inherit a decade-old toolchain split—crate-granular front ends, heavyweight LLVM middle and back ends @lattner2004llvm, ambient POSIX standard libraries, and unconfined procedural macros and build scripts—that turns every edit into a multi-second or multi-minute wait.

When autonomous coding agents and large teams author, refactor, and test systems software at hundreds of edits per hour, that compromise collapses—and a deeper economic inversion emerges. In a human-constrained era, conventional wisdom counseled against "reinventing the wheel": teams glued together third-party compilers, `libc` shims, C libraries, and cloud SDKs because engineering hours were scarce. In the LLM era, autonomous agents can continuously *hill-climb* against objective ground-truth oracles—hardware-floor cycle counts, differential fuzzers against nightly `rustc`, shrinking deterministic simulators, and machine-checked proof kernels—at machine speed. Under automated hill-climbing, *every opaque third-party vendor, upstream RFC committee, or foreign C dependency becomes a hard wall where optimization stops*. Owning the entire vertical stack in one auditable, zero-backward-compatibility codebase lets LLMs co-evolve language semantics, standard library primitives, IR passes, machine codegen, and confinement verifiers in a single atomic edit—never waiting years for an external vendor roadmap.

The central ambition of _Blaze_ is therefore both technical and philosophical: to build *the sovereign systems primitive for LLMs and humans alike*—combining *Python's instantaneous edit-to-run feedback loop* with *Rust's zero-cost abstractions, memory safety, deterministic auditability, and hardware-floor machine code*. Crucially, Blaze elevates performance optimality to a correctness invariant: _when clean, explicit, high-level code fails to compile to the hardware floor—or falls behind hand-tuned code by more than a narrow margin—Blaze treats the gap as a compiler or language defect to fix directly, never an excuse for leaky workarounds or silent degradation_.

Five concrete pathologies in the conventional Rust stack prevent reaching this ideal:

+ *Crate-level invalidation and volatile memory caches.* Compiling whole crates tied to local checkout paths forces single-body edits to cascade across crate boundaries and relink steps. Daemon-based incremental front ends keep large syntax trees in process RAM that evaporate on restart (Blaze's own retired first-generation front end consumed 21–45 s and 3.4–4.6 GiB on cold standard-library resolution).
+ *Optimizing overwhelmingly cold code.* Roughly 98% of functions compiled during development and testing are cold, loop-free, or diagnostic paths. Running every function through materialized SSA builders, multi-round fixpoint optimizers, and graph-coloring register allocators wastes orders of magnitude of compile time.
+ *Monomorphization explosion.* Eager monomorphization replicates generic bodies for every concrete type tuple. Direct measurement of Blaze's own workspace observed *781,591 monomorphized instances* emitted from *70,925 source bodies*—an *11.0#sym.times expansion*—inflating lowering, optimization, register allocation, and binary size alike.
+ *Ambient runtime authority and hidden allocators.* Implicit global heaps, clocks, filesystem paths, operating-system threads, and destructive future cancellation entangle business logic with kernel state, obstructing deterministic simulation testing @zhou2021foundationdb and preventing zero-overhead arena allocation without duplicating container families.
+ *Unconfined compile-time execution.* Procedural macros and build scripts execute arbitrary native binaries with full developer credentials, breaking both cache hermeticity and supply-chain auditability.

== Core Thesis and Lexicographic Goal Order

Blaze resolves all five pathologies by vertically owning every layer of the stack—language extensions, pinned standard libraries, front end, intermediate representation, non-LLVM backend, parallel linker, just-in-time launcher, native fault-isolation verifier, and formal proof kernel—around one unifying thesis:

#formal-block(kind: "Thesis", title: "Pure Content-Addressed Vertical Integration")[
  Every compilation, verification, execution, and profiling artifact is a *deterministic pure function of normalized content*, keyed before work from token structure and validated by a sealed read list of positive and negative queries. Immutable records are written once to a local content-addressed store, read in place solely through the operating-system page cache, and executed through one unified JIT and AOT machine-code format under compiler-enforced capability confinement.
]

Whenever engineering trade-offs arise, Blaze resolves them under a strict lexicographic *goal order*:
+ *Incremental edit, lint, and test latency* (including large crates, concurrent git worktrees, cold page caches after restart, and selective test re-execution);
+ *Memory footprint* (bounded by live worker bump frames plus read-only mapped records, with zero in-process buffer pools);
+ *Cold compile latency* (accelerated through witness-table generics, deforested cold instruction selection, and barrier-free forward-wake parallelism);
+ *Non-blocking background reclamation* (append-only immutable segments whose compaction never blocks an active build);
+ *Disk footprint* (content-deduplicated across checkouts, compressing only sealed cold segments).

Remote caching sits cleanly atop the exact same keys and record format as an opt-in layer, never distorting local design choices.

== System Scale and Contributions

Blaze is a live, self-hosted system rather than a research mock-up. Its public workspace comprises *260 crates* (174 compiler and core crates plus 86 application and harness crates) totaling *3.8M lines of Rust across 6,429 non-vendor source files*, with *159 `#![no_std]` capability-clean crates* and *zero `rustc` call sites* inside the compiler tree (enforced at hard zero by continuous integration; the Stage-0 `rustc` bootstrap has been deleted from release automation). This paper serves as Blaze's canonical architectural reference and makes six contributions:

+ *Read-addressed, item-granular compilation (§2):* Demand-driven compilation over sealed record boundaries and succinct segments, rateless CAS reconciliation, and a transactional code database with alpha-equivalent identity and an in-memory differential overlay.
+ *Unified capability allocation and zero-LCD standard library (§3):* Zero-stored-allocator containers, lexical regions, hardware-floor OS bindings, and a shared algebra for inferred GPU and CPU layouts with verified schedules.
+ *Unified non-LLVM backend and witness-table generics (§4):* A three-layer contract separating author intent from functional erasure and silicon lowering, combining a deforested cold selector, single-pass acyclic e-graph optimization, backwards linear-scan register allocation, parallel linking, and Swift-style witness-table generics with profile-guided monomorphic tier-up.
+ *Three-tier native confinement and integrated formal verification (§5):* Compile-time reflection, Lean-4-verified base-relative AArch64 Software Fault Isolation without WebAssembly, deterministic hypervisors, 230 Lean-4 theorems, an in-process proof kernel, and shrinking deterministic simulation gated by planted-bug controls.
+ *Honest empirical evaluation (§6):* Direct measurements across startup, incremental edits, native AArch64 throughput against LLVM, cold code generation, parallel linking, and self-hosting, alongside an explicit inventory of open bottlenecks.
+ *Objections, replies, and future architectural directions (§7):* A steel-manned philosophical dialogue confronting seven central critiques from the Rust, Python, and systems communities—from ecosystem fragmentation and vertical sovereignty to dynamic-language ergonomics and TCB scope—paired with concrete replies and open directions.

#figure(
  kind: image,
  supplement: [Figure],
  scope: "parent",
  placement: top,
  fig-pipeline(),
  caption: [
    *End-to-end Blaze architecture.* Source text (or transactional code-database overlays) is outlined at item granularity into normalized token keys. Pure demand-driven tasks communicate exclusively through immutable content-addressed records read in place from the kernel page cache. Both interactive lazy JIT execution and standalone parallel AOT export share one unified non-LLVM backend split across a deforested cold path and an optimizing hot path.
  ],
) <fig-pipeline>

// ============================================================================
// 2. SYSTEM ARCHITECTURE & CONTENT-ADDRESSED COMPILATION
// ============================================================================
= System Architecture and Content-Addressed Compilation

@fig-pipeline illustrates Blaze's end-to-end architecture. Rather than mutating whole-crate syntax trees across sequential passes, Blaze structures every compiler stage as a demand-driven, pure item-grain query emitting an immutable, byte-aligned binary record persisted in a local content-addressed store.

== Sealed Front-End Boundaries and Non-Blocking Pull Tasks

All language semantics live strictly inside the front end behind two sealed query boundaries: a *record-only interface* that answers questions about any crate exclusively from persisted records (with no access to raw source text), and a *source-bearing sub-interface* granted solely to the crate currently being compiled under an explicit proof token.

Every command asks one top-level question—check these bodies, run `main`, or export a standalone executable—and pulls only the records strictly required:
- *Linear item outlining:* Each file is outlined in one linear pass over parser events without keeping a syntax tree (measured at roughly 1~μs per line single-threaded), emitting item-relative spans and token-normalized digests.
- *Module-cell name resolution:* Name resolution decides individual `(module, namespace, name)` cells on demand. Glob imports are stored as graph edges rather than copied tables and evaluated as least fixed points satisfying Rust's expansion-time resolution rules, so adding a public item to a glob-imported module rewrites zero importer records.
- *Indexed trait impl lookup:* Per-crate negative-absence records eliminate irrelevant dependency crates in a single probe before consulting per-shape impl buckets; type checking then runs one function body at a time over an explicit non-recursive work stack backed by a data-oriented port of Rust's next-generation trait solver.

Crucially, *a task never blocks an operating-system thread waiting on an uncomputed dependency*. When a recursive type-checking or resolution task encounters an unavailable signature or impl bucket, it yields a typed need set, parks its lightweight state, and resumes once producer tasks merge—never restarting from the top. Because checked bodies persist the set of facts they needed, subsequent incremental checks prefetch those records ahead of time and complete in one pass without parking.

== Page-Cache-Only Storage and Zero Persistent Dependency Graphs

Blaze rejects both long-lived in-process daemon caches (which bloat resident memory and vanish on reboot) and persistent reverse dependency graphs (which suffer write amplification and brittle invalidation). All records live in append-only, generation-flipped plain store segments:
- *Zero-copy reads:* Small records read via `pread` directly into a worker's bump frame; large plain arrays map read-only via `mmap`. The kernel page cache is the sole cache.
- *Verify-once trust:* Segments written by the current process are trusted; segments opened from prior boots or fetched remotely are structurally and cryptographically verified once into an unforgeable proof token, eliminating redundant hot-path validation.
- *Lock-free writes and enforced determinism:* Each worker appends to its own segment, synchronizing only on atomic generation flips. Determinism is enforced by the storage protocol itself: attempting to write distinct bytes under an existing key triggers a typed conflict refusal rather than silently overwriting.
- *Automatic cross-worktree sharing:* Because keys never embed checkout paths, hostnames, timestamps, or ephemeral interned IDs, independent git worktrees or CI workspaces with identical item text share every front-end, lint, proof, and machine-code record automatically.

== Read-Addressed Keys and Cache-Key Soundness

A naive Merkle build system hashes each function together with the hashes of all reachable callees. In Rust—where preludes are glob-imported and traits span crates—deep pre-work hashing cascades every signature edit across the dependency graph. Blaze separates *what is requested* (the pre-work key $K$) from *what the computation actually read* (the sealed read list $R$), as shown in @fig-cas-soundness.

#figure(
  kind: image,
  supplement: [Figure],
  placement: top,
  fig-cas-soundness(),
  caption: [
    *Read-addressed caching.* Pre-work key $K$ depends solely on normalized token content, producer identity, and namespace. All external observations—including negative absences and configuration outcomes—enter sealed read list $R$.
  ],
) <fig-cas-soundness>

#formal-block(kind: "Invariant", title: "Cache-Key Completeness and Read-Addressed Soundness")[
  Let $tau(i)$ denote the trivia-free normalized token stream of item $i$ (canonicalizing self-references to `"self"` and encoding positions item-relatively), $p$ the cryptographic producer digest derived from the compiler's own crate sources, and $cal(W)$ the ambient compilation world. Every pre-work key $K = H("domain" || "len"(x_1) || x_1 || dots.h.c)$ is encoded exclusively through a length-prefixed, kind-tagged key writer so encoding is injective:
  $ K(x) = K(x') arrow.double.r x = x'. $
  When a pure task $f$ evaluates $K$ under world $cal(W)$, every query $q$ traverses a sealed recorder appending $(q, cal(W)(q))$ to $R$, where $cal(W)(q) in {"Have"(v), "Absent", "Refused"(k)}$. Caching is sound iff for all worlds $cal(W), cal(W)'$:
  $ (forall (q, a) in R, med cal(W)'(q) = a) arrow.double.r f(K, cal(W)') = f(K, cal(W)). $
]

Three consequences follow directly from this invariant:
+ *Zero-cost formatting and comment edits:* Because item keys hash normalized tokens and retain item-relative coordinates (computing file, line, and column only when rendering diagnostics), reformatting, editing comments, or shifting line numbers invalidates zero downstream records.
+ *Single-pass all-configuration checking:* Crate keys omit target, feature flags, and configuration switches. Every conditional-compilation probe is recorded as a Boolean Decision Diagram atom, forking a task only on atoms it genuinely observes. An item reading zero configuration atoms is verified once across all targets and feature sets; one reading $k$ atoms forks at most $2^k$ times (bounded explicitly with a diagnostic cap).
+ *Barrier-free Kahn forward-wake scheduling:* In cross-function link-time optimization, Blaze replaced discrete wavefront batch barriers with a single continuous Kahn forward-wake DAG prioritized by upfront Longest Processing Time (LPT) critical-path weights computed in one $O(V+E)$ reverse-Tarjan pass:
  $ w("scc") = w_"self"("scc") + max_(p in "parents"("scc")) w(p). $
  Large straggler strongly connected components dispatch immediately while leaf functions saturate idle cores via lock-free atomic decrements.

== Transactional Code Database and Alpha-Equivalent Identity

Blaze treats source files on disk as a human and Git projection rather than the compiler's primary database. Its transactional item-Merkle code database—implemented in `#![no_std]`, zero-unsafe sans-IO Rust atop alternating superblocks, a write-ahead log, and append-only slabs—ingests workspaces into content-addressed records, exports cleanly to Git packfiles with attestation commit trailers, and supports zero-disk-write transactional overlays for speculative refactoring and agentic edits.

Every item carries an *alpha-equivalent De Bruijn canonical identity* derived via BLAKE3 independently of local variable names, whitespace, comments, and source spans, referencing callees by their canonical Merkle DAG. Renaming local bindings or moving functions across modules updates only the human-path projection while invalidating zero callers, proof certificates, optimization profiles, or warm code slots. A bounded-fuel, `#![no_std]` Normalization-by-Evaluation (NbE) engine provides canonical beta-eta normal forms for compile-time constants and type-level computation.

The Code DB's `diff_overlay` maintains in-RAM DBSP-style deltas over an immutable Daciuk FST `BaseTree`. Each warm single edit takes one FST lookup, two `LtHash` operations, and one drain visit. The fixed operation count is independent of the number of files in the measured overlay (@tab-compiler-fixtures).

== Rateless Reconciliation and Succinct Segment Storage

The remote CAS reconciles bundle sets in 0.5 RTT using a rateless invertible Bloom lookup table (IBLT). A stream of coded symbols lets the receiver recover the symmetric difference without an upfront estimate of its size. Systematic random linear network coding (RLNC) sends source packets alongside fountain-coded repair symbols over $"GF"(2^8)$ with primitive polynomial `0x11d`. Peers can recode repair symbols for onward delivery.

*Membership, identity, and rank.* The homogeneous `RibbonFilter` solves its banded system by on-the-fly Gaussian elimination over $bb(F)_2$ with 64-bit bands. `PtrHash` provides minimal perfect hashing with branchless, single-cache-line `index(key)`. `LtHash` maintains order-independent segment set checksums and overlay root digests with $O(1)$ multiset updates across 1,024 `u16` lanes derived via BLAKE3 XOF. RE-PGM builds a greedy $O(n)$ convex-hull piecewise linear approximation with error bounded by $plus.minus epsilon$. Rank-Equispaced Promotion indexes the segments, and `RePgmView` reads them directly from mapped bytes.

*Topology, offsets, and paths.* The succinct BP tree represents topology in $2n$ balanced-parenthesis bits and uses a 1,024-bit Range Min-Max tree for navigation. Partitioned Elias–Fano supports $O(1)$ `select` and `next_geq` on mapped offsets. Four-way interleaved rANS entropy-codes manifest columns with a 12-bit model. The incremental Daciuk minimal FST merges equivalent path suffix states and supports zero-heap-allocation lookup.

*Reclamation.* MiDAS separates hot and cold data across three streams and compacts at EOF in a single pass (`merge_passes == 1`). Scan-resistant S3-FIFO governs root eviction. @tab-storage-fixtures reports the measured effects on write amplification and hot-root retention alongside the storage and wire fixtures.

// ============================================================================
// 3. LANGUAGE FOUNDATIONS & CAPABILITY STANDARD LIBRARY (bstd)
// ============================================================================
= Language Foundations and Capability Standard Library (`bstd`)

Blaze is a *strict backward-compatible superset* of pinned nightly Rust: ordinary ecosystem crates compile with standard Rust semantics, refusing only known compiler soundness holes. Under Blaze's opt-in edition, the language introduces orthogonal extensions designed explicitly for LLM-authored and formally audited systems—optimizing for *unambiguous intent, local verifiability, and zero-cost hardware control* rather than minimizing keystrokes.

== Unified Capability Allocation and Lexical Regions

Systems languages traditionally force an unsatisfactory choice: embed an ambient global allocator in every collection (precluding `#![no_std]` determinism and scoped arena lifetimes) or parameterize every collection by an allocator type and store an allocator pointer inside every struct (inflating headers by 8–16 bytes, contaminating generic signatures, and spawning duplicate arena-specific container families).

Blaze resolves this dichotomy permanently through *unified capability allocation*, backed by all six front-end and borrow-checker compiler gates and actively migrating across the compiler workspace (removing over 4,800 legacy container usages across sixteen compiler crates):
+ *Zero stored allocator bytes:* Twelve canonical collections—vectors, strings, Structure-of-Arrays tables, Swiss-table maps and sets, insertion-ordered maps and sets, bucketed slabs, flat compressed-sparse-row lists, bit-packed columns, boxes, and ordered queues/trees—store only their data header (for example, a 16-byte pointer, length, and capacity using 32-bit indices), replacing roughly 65 legacy duplicate types.
+ *Contextual allocation capabilities:* Growing operations declare an explicit allocation capability (`using alloc`), resolved statically from enclosing lexical regions, caller capability parameters, or explicit scoped providers. Zero or ambiguous providers are hard compile errors with no silent fallback.
+ *Lexical regions and zero-instruction bump teardown:* Binding a lexical region ties every container allocated within it to that region's lifetime, statically preventing cross-allocator frees and use-after-free. Compiler-elaborated contextual teardown executes deterministically on every control-flow exit (`return`, early error propagation, overwrite, unwind). Whenever a region's allocator is a bump arena and the element type requires no destructor, teardown elides completely to *zero machine instructions*, reclaiming the entire arena in $O(1)$ at region exit.

#formal-block(kind: "Typing Rules", title: "Region-Bound Capability Allocation and Elided Teardown")[
  Let $Gamma$ track value bindings and $Delta$ track active lexical allocation regions. Unambiguous capability resolution and bump-arena teardown elision obey:
  #v(3pt)
  #align(center)[
    #infrule(
      "T-Grow",
      $Gamma; Delta tack.r v : "&mut Vec<"T">" "in" r quad Delta scripts(tack.r)^! r : "Alloc" quad Gamma; Delta tack.r x : T$,
      $Gamma; Delta tack.r v."push"(x) : "Result<(), Full>"$,
    )
    #v(5pt)
    #infrule(
      "T-Region",
      $Delta, r:A tack.r e : tau quad r in.not "ftv"(tau) quad "BumpAlloc"(A) and not "needs_drop"(Gamma_r)$,
      $Delta tack.r ("region" med r = A; med e) : tau arrow.squiggly "drop_insts"(r) = 0$,
    )
  ]
  Here $Delta scripts(tack.r)^! r : "Alloc"$ enforces a *unique* in-scope allocator provider, while $r in.not "ftv"(tau)$ statically prohibits escaping any container whose storage outlives region $r$.
]

== Zero-LCD Hardware-Floor Standard Library (`bstd`)

Blaze's `#![no_std]` standard library (`bstd`, enforced across 159 capability-clean workspace crates) rejects Lowest-Common-Denominator (LCD) POSIX abstractions and C wrapper libraries:
- *Direct pure-Rust kernel interfaces:* Platform layers speak directly to optimal native kernel ABIs—Linux `io_uring` zero-copy submission and multishot receive, `AF_XDP`, Mellanox RDMA verbs, `statx`, and KVM; macOS `kqueue`, APFS clonefiles, bulk directory attribute scans, `Hypervisor.framework`, and Metal; Windows `IOCP`, Registered I/O, ReFS extent cloning, and WHPX; and bare-metal NVMe submission/completion rings—with zero `libc`, `liburing`, or `libibverbs` shims.
- *Monotonic capability attenuation:* Program entry points receive explicit typed authorities for filesystems, networking, clocks, randomness, and environment variables, which narrow monotonically (for example, narrowing a subtree directory capability to a flat directory or child path is formally proved monotone in Lean 4). Because core algorithms are pure sans-IO state machines with zero ambient state, the identical code executes unchanged against Linux `io_uring`, macOS `kqueue`, or Blaze's deterministic simulator.
- *Self-contained batteries:* `bstd` ships zero-third-party-dependency `#![no_std]` implementations of canonical binary and structured data codecs, post-quantum hybrid cryptography (SHA-3, ML-KEM-768/1024, SLH-DSA, and X-Wing hybrid KEM, replacing `ring` and `rcgen`), declarative CLI parsing, entity-component storage, a Git engine, and a terminal emulator core.

== Orthogonal Language Extensions for Verifiable Systems

Complementing capability allocation, Blaze's edition introduces seven orthogonal language features:
+ *Statically checked effect rows:* Functions carry checked effect sets over five semantic primitives—panic, allocation, blocking, divergence, and interior-mutable state—computed bottom-up over call-graph strongly connected components, with pure functions guaranteed total and effect-free.
+ *Single-value and relational refinements:* Pattern types narrow integer intervals (preserving single-byte niche optimizations), enum variant subsets, and finite compile-time constant sets, paired with inline precondition, postcondition, and struct invariant clauses.
+ *Disjoint view borrows and write-only out-references:* Structural field projections permit independent borrowing of non-overlapping struct fields without artificial refactoring, while write-only out-references eliminate uninitialized-memory wrappers and redundant return-value copies.
+ *Parametric linearity:* Linear resource handles (transactions, scoped tasks, leased DMA buffers, protocol requests) cannot be silently dropped on any exit or error path and must be discharged explicitly.
+ *Declarative memory and wire layouts:* Structure-of-Arrays layout attributes compile array-of-struct definitions directly into alignment-sorted contiguous columns indexed by length-branded indices (eliminating bounds checks and cache-line waste), while versioned wire attributes generate canonical zero-copy binary codecs inside the compiler.
+ *Guaranteed tail calls and non-cancelling direct-style actors:* Concurrent protocols compile into zero-allocation, zero-pin sans-IO state machines minimized to their canonical Myhill–Nerode form. Built atop Software Fault Isolation, Blaze's actor runtime exposes three orthogonal primitives—straight-line execution over exclusive memory slices and block volumes, share-nothing actor spawning with socket rebinding (eliminating shared locks and raw threads), and typed inboxes with passive non-cancelling waits (forbidding destructive `select!` cancellation bugs) plus loop-top safepoints enabling live code upgrades without dropping active connections.
+ *Tier-0 compile-time reflection:* Structured type reflection, compile-time field iteration, and computed types replace procedural macros across serialization, schema hashing, teardown derivation, and ownership analysis with pure compile-time evaluation.

== `#![no_std]` GPU Stack and CuTe Layout Algebra

The GPU stack's layout and scheduling algebra uses `#![no_std]` Rust with zero allocation and zero `unsafe`. `CuteLayout` maps logical coordinates to physical offsets and provides `coalesce`, `compose`, `complement`, `logical_divide`, and `left_inverse` / `right_inverse`. `TvLayout` partitions a tile into thread and per-thread value coordinates. XOR `Swizzle` changes the address mapping, and a static `ConflictFreeProof` certifies shared-memory bank-conflict freedom.

TileLang-style `infer_tile_layouts` runs Strict, Common, and Free inference in that order. For `target.banks > 0`, it synthesizes swizzled, bank-conflict-free shared-memory tiles. For `target.banks == 0`, it synthesizes cache-line-aligned array-of-structures-of-arrays (AoSoA) layouts and SME2 ZA tiles. An `async_copy` returns a linear `AsyncCopyToken` whose `.wait()` consumes it and yields `TileView<Shared>`. Schedule verification checks a `Schedule` for the `LoopNest` against its `TargetModel` and yields a `VerifiedSchedule`.

SoCal's `FactoredTree` derives recursive SoA columns through `#[blaze::reflect]` and `inline for` without `macro_rules!`. Its comparison against boxed expressions appears in @tab-compiler-fixtures.

// ============================================================================
// 4. COMPILATION PIPELINE, WITNESS GENERICS & NON-LLVM BACKEND
// ============================================================================
= Compilation Pipeline, Witness Generics, and Non-LLVM Backend

Blaze's backend rejects the assumption that one monolithic optimizing pipeline can simultaneously deliver Python-like incremental velocity and peak bare-metal throughput. Instead, Blaze partitions responsibility across an explicit three-layer contract (@tab-three-layer) and lowers every execution mode through one columnar SSA low-level intermediate representation (LIR) and one position-independent machine-code record format.

#figure(
  scope: "parent",
  placement: top,
  booktable(
    columns: (1.05fr, 1.45fr, 1.55fr),
    align: (left, left, left),
    header: ([Layer], [Owned Responsibilities], [Compiler and Language Mechanism]),
    rows: (
      (
        [*1. Author & Lints*],
        [Memory layout (AoS vs. SoA), effect discipline, explicit allocation, algorithmic complexity, constant-time secrecy],
        [Declarative layout and wire attributes, contextual allocation capabilities, effect rows, constant-time typing, and profile-guided lints—never brittle backend guesswork],
      ),
      (
        [*2. Functional Erasure*],
        [Zero-cost lowering of functional combinators, closures, state machines, and structured compute],
        [Deterministic defunctionalization, inlining, scalar replacement, pure-call GVN, stream fusion, loop bounds-check hoisting, guaranteed tail calls, and Myhill–Nerode minimization],
      ),
      (
        [*3. Silicon Optimizer*],
        [Microarchitectural lowering: instruction selection, register allocation, SIMD width, loop scheduling, hot/cold code layout],
        [Single-pass acyclic e-graph, unified MemorySSA, pure-SSA typed machine IR, Apple Silicon macro-op fusion, NEON/SVE/SME2/AVX2, and Ext-TSP block ordering @newell2020exttsp],
      ),
    ),
  ),
  caption: [
    *Blaze's three-layer Author/Lints vs. Functional Erasure vs. Silicon Optimizer contract.* High-level layout and effect decisions are locked explicitly in types and check-time diagnostics rather than inferred heuristically; the optimizer focuses exclusively on silicon lowering.
  ],
) <tab-three-layer>

== Flat ZIR and AIR with Fused Lint Dispatch

`BZZIR01` stores untyped ZIR in flat SoA columns. `BZAIR01` stores typed SSA AIR in a single buffer. The transition from `StageA` to `StageB` runs in place with zero reallocation, and `AirToSink` streams the result with zero allocation. Verification covers 5,760 `blaze-sim` deterministic simulation seeds and 225 `#![no_std]` files containing 7,201 items.

The lint automaton fuses Clippy and `rustc` checks into one linear `Pass::walk` with $O(1)$ typed dispatch per event. Constant discriminant bitmasks and perfect hashes select handlers gated by `ActiveLintMask`. Of 838 registered Clippy lints across 10 groups, 231 are implemented, including 100% of `clippy::correctness`. Fusion removes 26 legacy rescans and 4,200 lines.

The lexer uses a pure associative `StackMonoid` to summarize bracket effects. A 16-lane Hillis–Steele prefix scan, `prefix_scan_braces_16`, computes brace prefixes with zero `unsafe` and zero intrinsics. Cyclic dataflow uses bit-packed Boolean SpGEMM and repeated squaring of distributive transfer functions in the `(Trans, Gen)` semiring (@tab-compiler-fixtures).

== Columnar LIR, Pure-SSA Machine IR, and Contextual E-Graphs

After borrow checking, Blaze lowers typed bodies into columnar SSA LIR using *guaranteed return-value destination-passing*: fresh uninitialized aggregate bindings pass their destination stack slot directly into array-repeat and aggregate constructors, eliminating temporary bulk copies before optimization begins.

Blaze's custom V3 AArch64 optimizing backend—which retired over 9,500 lines of legacy instruction-disassembling passes and 2,300 lines of duplicated memory optimizers—is organized around four components:
+ *Single-pass Acyclic E-Graph:* Adopting Cranelift's acyclic e-graph architecture @fallin2023aegraphs, Blaze runs a single linear dominator-tree preorder pass over flat CFG tables using union-find equivalence classes and a dominator-scoped hash-consing table with $O("block")$ rollback. Algebraic identities, constant folding, associative reassociation, Granlund–Montgomery magic division, FMA contraction, guarded store-to-load forwarding, and pure-call numbering fire inline, followed by bottom-up cost extraction and liveness-guided elaboration with integrated dead-code elimination—running *9.05#sym.times faster* than Blaze's prior multi-round fixpoint optimizer.
+ *Unified MemorySSA:* Partitions proven non-escaping stack slots and disjoint-base Rust alias proofs from escaped heap memory versions, unifying store-to-load forwarding, dead-store elimination, slot compaction, and memory loop-invariant code motion in a single pass.
+ *Pure-SSA Typed SoA Machine IR:* Represents AArch64 machine code in bump-allocated Structure-of-Arrays columns with typed opcodes, explicit condition flags, attached relocation/trap/unwind metadata, structural pre- and post-allocation verification, and single-pass encoding. Post-allocation passes perform post-index load/store widening, load/store pairing, and Apple Silicon single-micro-op macro-fusion; instruction scheduling operates over 128-instruction bitmask windows with register-pressure spill guards and bounded Beam-4 hot-loop scheduling; register allocation exploits a 28-register frameless leaf pool.
+ *Ephemeral Whole-Program Zero-ABI:* Cached item-grain code records strictly preserve standard platform C ABIs so they remain universally reusable across builds. During standalone AOT export, however, internal non-address-taken callees are ephemerally promoted to a wide internal calling convention (15 general-purpose and 16 floating-point argument registers), cold preserve-all stubs, and bottom-up Tarjan SCC interprocedural register allocation.

Contextual equalities use dominator-scoped `ColorId` layers (`ScopedCtxEq`) over the shared base union-find table. Dominating `Op::Br` edges carry equalities, inequalities, constant ranges, and non-null facts into successor contexts. Popping a context takes $O(1)$ with zero per-branch cloning. Replacing `DiseqTable` and `CtxEqUndo` removes 133 net lines. This context pop is distinct from the hash-consing rollback described above.

== Deforested Cold Code Generation and Three-Tier Profiles

To avoid paying optimizing-compiler overhead on the roughly 98% of workspace functions that are cold or loop-free, Blaze divides emission into three explicit tiers:
- *Fast tier (cold and loop-free functions):* Bypasses LIR materialization altogether through a *deforested direct instruction selector*. Implementing the LIR builder sink interface directly, it streams each lowered operation straight into a single frame-arena machine function using shared instruction-selection helpers—achieving *zero LIR op-column allocations*, zero pre-analysis passes, and *86.8% coverage of real Rust `std`* (98.1% of all cold functions without unwind landing pads). Register allocation uses a single-pass backwards SSA linear-scan allocator with $O(1)$ bitmask register selection and backwards Belady furthest-next-use eviction—eliminating interference graphs and per-virtual-register BFS, running *3.14#sym.times faster* than full coalescing allocation and *219–254#sym.times faster* end-to-end than the optimizing tier on large functions.
- *Mid-opt tier (unprofiled loops):* Executes strictly linear acyclic e-graph optimization, loop-invariant code motion, bounds-check elimination, and coalescing allocation while skipping superoptimization, loop tiling, and SLP vectorization.
- *Optimizing tier (profile-hot functions and explicit opt-all):* Runs the full 25-pass silicon optimizer stack guided by branch entropy and profile weights.

TPDE's `DirectFastIselSink` streams selection with forward reference-counted allocation, freeing registers at last use and recycling 8 B and 16 B spill slots. It folds addressing modes and immediates as operations arrive and eliminates bailouts for `I128`, SIMD, floating point, tail calls, and `ByVal`. @tab-compiler-fixtures reports register-pressure results for this path.

== Swift-Style Witness-Table Generics with Profile-Guided Tier-Up

To break the measured 11.0#sym.times monomorphization blowup (781,591 instances from 70,925 source bodies), Blaze combines two layers of generic deduplication:

+ *Four-tier witness-free shape canonicalization:* Iterative data-type and body usage analysis classifies every generic parameter (including enclosing `impl` parameters at walk insertion) as unused (e.g., phantom markers), opaque thin pointer (used exclusively behind thin references or raw pointers), layout-only (distinguished solely by size, alignment, ABI register class, niche shape, and absence of drop glue), or concrete. Distinct ABI shapes (floating-point vs. integer, signed vs. unsigned narrow integers, differing niches, or any reflection/`Drop` usage) never falsely merge.
+ *Reference and by-value witness-table generics:* Drawing on Swift's reabstracted witness tables @swift2019abi, Blaze extends sharing to trait-bounded generics—both behind references/boxes and *by value* (@fig-witness). For cold call sites, Blaze emits *one* shared polymorphic body parameterized by a deduplicated witness table carrying type size, alignment, drop glue, and trait method pointers. By-value generic locals allocate dynamically sized stack space using frame-pointer-anchored dynamic stack allocation, stack save/restore, zero-sized fast paths, and 4 KiB guard-page probes on both AArch64 and x86-64. Each concrete instantiation lowers to a two-instruction trampoline supplying its witness table. Once a concrete specialization crosses a runtime call threshold (64 invocations) or carries profile weight, a background worker compiles a fully devirtualized, monomorphic optimized version and atomically publishes it into the function's dispatch slot.

Phase 3 extends witness sharing to `Vec<T>`, Swift value-witness-table extra-inhabitant niches for `Option<T>`, and owned `Result<T, E>`. CSSPGO profiles (`BPG3`) specialize witnesses by calling context. For ARM64 enums carrying a non-null thin pointer, `TagEncoding::TbiTopByte` packs an 8-bit tag into bits 56 through 63, reducing the representation from 16 B to 8 B. A single `lsr #56` decodes the tag, and Top Byte Ignore permits dereference without masking.

#figure(
  kind: image,
  supplement: [Figure],
  placement: top,
  fig-witness(),
  caption: [
    *Witness-table generics with JIT and PGO tier-up.* Cold instantiations share a single compiled witness body (supporting both reference and dynamically stack-allocated by-value parameters) through tiny trampolines. Hot specializations promote atomically to devirtualized monomorphic optimized code.
  ],
) <fig-witness>

== Unified JIT and AOT Execution and Join-Semilattice Profiling

Interactive execution and standalone binary export share one position-independent machine-code record format across three explicit compilation modes:
- *Lazy JIT and warm memory-mapped images (default):* The in-process launcher maps code records into dual-mapped W⊕X memory behind one indirect slot word per function, compiling cold functions lazily on first call and retiring superseded bodies via thread epochs. Persistent warm code images map straight from the OS page cache on unchanged reruns with zero re-JIT overhead.
- *Parallel record compilation:* Eagerly compiles all reachable code records across all cores with zero AOT linking, accelerating short-lived CI scripts.
- *Parallel standalone AOT export:* Produces native Mach-O, ELF, and PE executables via a `#![no_std]`, zero-unsafe mold-style parallel linker @ueyama2022mold featuring 256-way parallel radix Identical Code Folding (ICF), two-pass parallel prefix-sum layout, zero-double-copy direct-write relocation patching, and parallel BLAKE3 Merkle build-ID hashing—producing bit-for-bit identical binaries across 1, 4, 8, and 16 workers.

The `--bundle` mode packages a self-contained JIT executable. For AOT, the Zig-style incremental linker patches exponentially padded Mach-O and ELF layouts in place via `mmap(MAP_SHARED)`. On Mach-O, the linker rehashes dirty 4 KiB pages for `LC_CODE_SIGNATURE` and publishes atomically using APFS copy-on-write.

Profile-guided optimization stores portable profiles separately from compiled code, keyed strictly by content identity rather than checkout paths. Merging profiles from CI shards, attested releases, and local runs forms a commutative, associative, idempotent join-semilattice ($a union.sq b$ via pointwise per-bucket maximum), ensuring order-independent optimization with zero double-counting.

// ============================================================================
// 5. THREE-TIER NATIVE CONFINEMENT & FORMAL VERIFICATION
// ============================================================================
= Three-Tier Native Confinement and Formal Verification

Running untrusted compile-time code and multi-tenant services typically forces a choice between unconfined native execution and WebAssembly's secondary ISA and runtime tax @haas2017wasm. Blaze unifies security, determinism, and live migration in a *three-tier native confinement architecture* (@fig-confinement) backed by a *three-tier formal verification stack*.

#figure(
  kind: image,
  supplement: [Figure],
  scope: "parent",
  placement: top,
  fig-confinement(),
  caption: [
    *Three-tier native execution and confinement model.* Tier 0 eliminates procedural macros via pure compile-time reflection. Tier 1 executes pure-Rust macros, build scripts, generic `std` binaries, and isolated actors as Lean-4-verified base-relative AArch64 SFI at native speed without WebAssembly. Tier 2 confines shell-out build scripts and C/FFI libraries inside cross-OS deterministic hypervisors driving one sans-IO sentry.
  ],
) <fig-confinement>

== Three-Tier Native Execution and Lean-Verified AArch64 SFI

+ *Tier 0 (Compile-time reflection):* Blaze and `bstd` metaprogramming executes purely through compile-time reflection, declarative layout/wire attributes, and bounded-fuel NbE—eliminating procedural-macro binaries altogether with zero syscalls and zero TCB expansion.
+ *Tier 1 (Lean-4-verified base-relative AArch64 SFI):* Pure-Rust procedural macros, pure-Rust build scripts, generic Rust `std` programs, and isolated actors compile to base-relative, offset-addressed AArch64 machine code checked by a `#![no_std]`, zero-unsafe, zero-allocation binary verifier. The verifier mirrors its Lean 4 specification and soundness proof bit-for-bit over instruction bitmasks exported directly from Lean 4, returning an unforgeable proof token consumed by the loader. It enforces five hardening profiles—including LFI's zero-instruction 4 GiB `UXTW` masking @yedidia2024lfi and Monocle's data-flow `and`-mask Spectre-PHT mitigation @monocle2025asiaccs. Because all tenant pointers are relative to base register `x26` with an in-slice shadow stack, compiled native binaries are *100% relocatable and live-migratable across nodes at native speed without WebAssembly*.
+ *Compiler-enforced capability broker and OIDC attestation:* Every Tier-1 hostcall crosses a dedicated platform-abstraction register (`x23`) into a sans-IO capability broker enforcing monotonically attenuated filesystem, network, environment, process, and resource policies. Per-crate capability tables default transitive dependencies to *no authority*, eliminating ambient supply-chain risk. For prebuilt package execution, Blaze accepts only minimal binary/record bundles bound by keyless GitHub Actions OIDC SLSA v1 provenance, refusing unattested or tampered artifacts loudly with zero silent fallback.
+ *Tier 2 (Deterministic hypervisors and OS sandboxes):* Shelling-out build scripts and explicit C/FFI libraries execute inside cross-OS kernel-less hypervisors (macOS `Hypervisor.framework`, Linux KVM, Windows WHPX) driving one shared sans-IO deterministic sentry that intercepts every syscall, records exact read, miss, and directory-listing traces for cache keys, and injects deterministic clocks and randomness. Following a November 2026 macOS page-table-monitor kernel panic triggered by mapping file-backed shared-cache pages into a guest stage-2 table, the macOS hypervisor enforces a strict type-level invariant permitting exclusively fresh anonymous private memory (currently gated behind explicit opt-in), complemented by deterministic OS confinement profiles (macOS Seatbelt and Linux Landlock ABI v4).

Tier-1 metering reserves `x27` as fuel. The emitter charges an instruction cost with `SUBS x27, x27, #cost`, followed by `B.LO` to the out-of-fuel target (`BRK #0xfe12`). The Rust binary verifier checks the structure, and `BinaryVerifier.lean` specifies the policy in Lean 4. Exhaustion depends on the executed path and its charges, with zero `SVC` and zero wall-clock nondeterminism.

#formal-block(kind: "Theorem", title: "AArch64 SFI Memory, Control-Flow, and Termination Soundness")[
  For any AArch64 instruction sequence $W in "u32"^n$ accepted by the binary verifier under policy $pi$, and any tenant slice $S = [x_"26", x_"26" + 2^k)$ with reserved register set $R_"pin" = {x_"23", x_"25", x_"26", x_"27", x_"30"}$:
  + *No direct syscalls:* $forall w in W, med "decode"(w) != "SVC" and "decode"(w) in.not "SysWrite"$.
  + *Pinned register preservation:* No instruction writes any $r in R_"pin"$ except metered `x27` fuel decrements and verified shadow-stack link-register saves and restores.
  + *Memory confinement:* Every load and store effective address $"ea"$ satisfies $"ea" in S$, enforced either by explicit data-flow masking against `x25` or unscaled 32-bit zero-extended `UXTW` addressing from `x26`.
  + *Control-flow and fuel confinement:* Indirect branches target solely verified `x23` hostcall slots or aligned intra-module destinations; every backward edge decrements fuel register `x27` and traps on underflow.
]

== Three-Tier Formal Verification and In-Process Proof Kernel

External proof scripts drift behind compilers and break incremental workflows. Blaze distributes formal assurance across three proportional tiers (@tab-fv-tiers), keying proof certificates by `(body, spec, callee_specs)` so editing a callee's implementation without altering its specification invalidates zero caller proofs.

#figure(
  placement: top,
  booktable(
    columns: (0.85fr, 0.45fr, 2.0fr),
    align: (left, center, left),
    header: ([Tier], [Share], [Mechanism, Analysis Domain, and TCB Scope]),
    rows: (
      (
        [*Type-System Proofs*],
        [\~99%],
        [Structural guarantees enforced in the compiler: region-bound capability allocation, linear resources, branded SoA indexing, pattern refinements, effect rows, and verify-once proof tokens],
      ),
      (
        [*Inline Specs & In-Process CIC*],
        [\~1%],
        [Inline contracts paired with static analyzers (Octagons, Size-Change Termination, CEGAR, Rely-Guarantee, Stuttering Simulation, Translation Validation) and an embedded `#![no_std]`, zero-unsafe Lean 4 CIC proof kernel],
      ),
      (
        [*External Lean 4 Checkers*],
        [\~0.01%],
        [Zero-TCB binary verifiers and single-source generated tables: 7,135 lines of AArch64 SFI Lean 4 specs (52.5k lines across `lean/` total) and 230 proved theorems (0 `sorry`), restricted strictly to standard axioms],
      ),
    ),
  ),
  caption: [
    *Blaze's three-tier formal verification hierarchy.* Proof effort concentrates in structural type safety while reserving external Lean 4 exclusively for tiny zero-TCB checkers.
  ],
) <tab-fv-tiers>

Rather than shelling out to an external theorem prover during compilation, Blaze embeds a complete `#![no_std]`, zero-unsafe Lean 4 Calculus of Inductive Constructions (CIC) kernel directly inside the compiler. It ships a self-checked zero-axiom prelude (45 theorems), falsify-first counterexample search, vacuity detection, symbolic LIR translation validation across all $2^(64k)$ inputs, and portable Lean `.export` certificates independently audited in a fresh kernel instance. Six core language metatheorems—memory and borrow safety, linear resource lifecycle, effect and capability lattice soundness, zero-axiom Wright–Felleisen progress and preservation, two-safety constant-time non-interference, and incremental cache-key completeness—are machine-checked alongside *three causal planted-soundness-hole controls* that the checker must refute with concrete counterexamples.

== Deterministic Simulation Testing and Planted-Bug Controls

Formal proofs serve as *additive evidence* atop deterministic simulation, never a substitute. Every concurrent, durable, crash-recovering, or garbage-collecting subsystem is validated by Blaze's shrinking choice-tape simulation engine driving a virtual clock, shuffled asynchronous completions, injected I/O errors, and torn-write power cuts, complemented by a bounded DPOR model checker simulating C11 relaxed-memory loads and byte-exact data races, plus Optimal Source-DPOR @abdulla2014optimaldpor, Wing–Gong linearizability @herlihy1990linearizability, and Generalized Büchi liveness checking. Across the workspace, Blaze's invariant ledger tracks *299 code invariants, 51 refinements, and 13 reference models* (241 tested, 92 simulated, 1 model-checked, 16 proved), every one coupled to a *planted-bug control* proving the oracle catches real regressions.

// ============================================================================
// 6. EVALUATION & MEASURED REALITY
// ============================================================================
= Evaluation and Measured Reality

To uphold strict scientific discipline, we report *only* measurements directly observed in repository harnesses, benchmark baselines, and continuous-integration records, explicitly separating #status-tag("Measured") empirical facts from #status-tag("Target") engineering goals.

== Incremental Check, Warm Startup, and Outlining Latency

@tab-eval-inc reports measured startup, incremental edit, and outlining latency across Apple M5 Max (18 cores) and a 128-core Linux AArch64 server.

#figure(
  scope: "parent",
  placement: top,
  booktable(
    columns: (1.50fr, 0.85fr, 0.90fr, 1.35fr, 0.55fr),
    align: (left, left, right, left, center),
    header: ([Workload], [Platform], [Latency / RSS], [Hardware Floor / Comparison], [Status]),
    rows: (
      (
        [Warm no-op check],
        [Apple M5 Max (18c)],
        [*4.69 ms* · 7.9 MB],
        [Within *2.88 ms* of `/usr/bin/true` (1.81 ms OS spawn floor); 1.20 ms in-main, 0.32 ms store open, 4 `mmap`s],
        status-tag("Measured"),
      ),
      (
        [CLI startup (`--version`, 64.2 MB binary)],
        [Apple M5 Max (18c)],
        [*3.17 ms* · 4.59 MB],
        [+0.97 ms above 784 KB minimal Rust binary (2.20 ms) from macOS chained fixups],
        status-tag("Measured"),
      ),
      (
        [1-file edit, 500-submodule crate],
        [Apple M5 Max (18c)],
        [*24.1 ms* · 34.0 MB],
        [$O(1)$ submodule dirtying; zero crate-wide re-resolution],
        status-tag("Measured"),
      ),
      (
        [1-file edit, `ripgrep` regex crate],
        [Apple M5 Max (18c)],
        [*39.1 ms* · 40.0 MB],
        [Multi-crate workspace incremental check (cold RSS: 753 MB)],
        status-tag("Measured"),
      ),
      (
        [Warm no-op package check],
        [Linux AArch64 (128c)],
        [*29.9 ms* (was 129.8 ms)],
        [*4.34#sym.times* faster via lock-free `statx` sweep and stat-validated package index (45 ms #sym.arrow.r 2.2 ms, 20.5#sym.times)],
        status-tag("Measured"),
      ),
      (
        [End-to-end smoke (`hello`: cold / no-op / edit / test)],
        [Apple M5 Max (18c)],
        [*1.4–1.8~s* / *0.0~s* / *0.2~s* / *0.2~s*],
        [Retired v1 front end required 21–45~s and 3.4–4.6~GiB for cold `std` check],
        status-tag("Measured"),
      ),
      (
        [Single-thread item outlining],
        [Apple Silicon (1c)],
        [*1.67~s* (`library/`) · *3.33~s* (workspace)],
        [1.53M LOC / 207k items & 2.63M LOC / 322k items: *\~1~μs/line* (32–51 MB/s)],
        status-tag("Measured"),
      ),
    ),
    text-size: 7.9pt,
  ),
  caption: [
    *Incremental check, warm startup, and outlining latency.* On Apple M5 Max, a warm no-op check completes in 4.69 ms total (only 1.20 ms inside `main`), approaching the 1.81 ms macOS process-spawn floor.
  ],
) <tab-eval-inc>

A controlled falsification experiment recorded in Blaze's engineering ledger underscores the value of measuring against hardware floors: removing 15.7 MB of binary size did not push warm check below 2 ms because macOS chained dynamic-linker fixups impose a fixed \~2.2 ms per-process spawn floor—establishing that sub-2 ms warm checks require persistent in-process REPL or RPC sessions rather than binary trimming.

== Non-LLVM Backend Code Quality (`blaze-zstd`)

To test whether Blaze's custom non-LLVM V3 AArch64 optimizer matches LLVM on complex, branch-heavy systems code, @tab-eval-zstd reports 21-pass interleaved single P-core medians on `blaze-zstd` (unmodified 4.85 MB and 19.39 MB corpora, verified bit-identical to `rustc` and RFC 8878) on Apple M5 Max.

#figure(
  booktable(
    columns: (1.40fr, 0.80fr, 0.78fr, 0.62fr),
    align: (left, right, right, right),
    header: ([Benchmark / Metric], [Blaze V3 (`opt`)], [`rustc` (LLVM)], [Ratio]),
    rows: (
      ([Compress Fast level -1 (MB/s)], [*792.60*], [787.40], [*1.007#sym.times*]),
      ([Compress Fast level -1, top-5 (MB/s)], [*805.30*], [799.70], [*1.007#sym.times*]),
      ([Compress Default level -3 (MB/s)], [564.60], [588.70], [0.959#sym.times]),
      ([Compress Default level -3, top-5 (MB/s)], [579.10], [600.90], [0.964#sym.times]),
      ([Decompress median range (MB/s)], [3,121.8–3,164.5], [3,157.50], [0.989–1.002#sym.times]),
      ([LZ77 fast scan leaf (instructions)], [*384*], [467], [$-83$]),
      ([LZ77 default scan leaf (instructions)], [*884*], [997], [$-113$]),
      ([FSE sequence packer leaf (instructions)], [*180*], [208], [$-28$]),
      ([Single-stream decode leaf (instructions)], [*338*], [352], [$-14$]),
    ),
    text-size: 8.1pt,
  ),
  caption: [
    *Non-LLVM AArch64 code quality on `blaze-zstd` (Apple M5 Max, 1 P-core, 21-pass interleaved medians; #status-tag("Measured")).* Blaze achieves zero legacy instruction-selection fallbacks (99.81% binary-wide pure-SSA coverage), byte-identical output to `rustc`, and matches or exceeds LLVM within 4% across all modes while emitting 14–113 fewer instructions on hot leaf kernels.
  ],
) <tab-eval-zstd>

== Cold Code Generation, Parallel Linking, and Self-Hosting

@tab-eval-perf summarizes directly measured compilation speedups across mid-end optimization, cold code generation, parallel linking, self-hosting, and test consolidation.

The pure-Blaze Linux ARM64 canary `v0.20261206.0` self-hosted with zero `rustc` invocations and was published to Cloudflare R2.

== Storage and Compiler Fixtures

@tab-storage-fixtures and @tab-compiler-fixtures report results by fixture. The Apple Silicon package check in @tab-package-check used seven phase buckets for clean-cold profiling.

#figure(
  booktable(
    columns: (1.6fr, 1fr, 1fr),
    align: (left, right, right),
    header: ([Apple Silicon workload], [Warm], [Clean cold]),
    rows: (([`blaze check -p blaze-cli`], [0.11 s], [30.5 s]),),
  ),
  caption: [*Package-check wall time.*],
) <tab-package-check>

#figure(
  scope: "parent",
  placement: top,
  booktable(
    columns: (0.90fr, 1.28fr, 2.12fr),
    align: (left, left, left),
    header: ([Mechanism], [Fixture], [Measured result]),
    rows: (
      ([Rateless IBLT], [CAS set deltas from 1 to 5,000], [1.00–1.46#sym.times symbol overhead. At 1, 5, 100, and 5,000 deltas respectively: 1.00, 1.20, 1.46, and 1.38#sym.times.]),
      ([Systematic RLNC], [30% packet loss], [100% recovery (168/168 trials)]),
      ([Ribbon filter], [8- and 10-bit fingerprints], [8.30 bits/key at 0.4% empirical false positives ($r = 8$); 10.37 bits/key at 0.095% ($r = 10$). 31% smaller than practical Bloom, with zero false negatives.]),
      ([PtrHash], [20,000 keys], [2.63 bits/key with zero collisions]),
      ([RE-PGM], [100,000 keys, $epsilon = 16$], [Uniform: 68 B, height 1. Skewed: 2,524 B (2.5 KB), height 2.]),
      ([BP tree], [50,000 nodes], [2.28 bits/node (14,264 B), 56–84#sym.times smaller than 128- and 192-bit pointer trees]),
      ([Interleaved rANS], [Manifest columns], [131,072 B to 25,954 B, a 5.05#sym.times compression ratio]),
      ([Partitioned Elias–Fano], [8,192 offsets], [3.77 bits/entry]),
      ([Daciuk minimal FST], [Path keys], [1.375 B/key (1.38 rounded) vs. 27.5 raw path B/key; 8,219 to 62 states, a 132#sym.times reduction.]),
      ([MiDAS], [EOF compaction], [One merge pass and more than 10#sym.times lower GC write amplification]),
      ([S3-FIFO], [Hot-root retention under a scan], [8/8 hot roots retained vs. 0/8 with LRU]),
    ),
    text-size: 7.9pt,
  ),
  caption: [*CAS transport, succinct storage, and reclamation fixtures.*],
) <tab-storage-fixtures>

#figure(
  scope: "parent",
  placement: top,
  booktable(
    columns: (0.91fr, 1.18fr, 2.21fr),
    align: (left, left, left),
    header: ([Mechanism], [Fixture], [Measured result]),
    rows: (
      ([TPDE forward allocation], [High register pressure], [Spill stores: 788 to 80 (10#sym.times reduction). Spill slots: 81 to 28 (−65%). Frame: 800 B to 368 B (−54%).]),
      ([Semiring squaring], [Cyclic dataflow], [64 rounds to 6 steps and 128 rounds to 7 steps]),
      ([SoCal `FactoredTree`], [55,360 nodes vs. `Box<Expr>`], [472 KB vs. 1,329 KB (2.81#sym.times less memory); 2.68#sym.times faster leaf mapping and 1.49#sym.times faster pre-order fold.]),
      ([Incremental Mach-O], [256-function padded link], [16.5 ms median patch vs. 44.4 ms full padded link]),
      ([Code DB overlay], [Warm single edit over 10,000 files], [405.3 μs warm latency]),
    ),
    text-size: 7.9pt,
  ),
  caption: [*Compiler and runtime fixtures.*],
) <tab-compiler-fixtures>

== Remaining Bottlenecks and Path to Sub-30 s Cold Self-Hosting

While warm checks (4.7–39 ms) and single-binary real-`std` AOT builds (5.21 s) are fast, cold full-workspace self-hosted compilation of the entire 174-crate compiler still requires minutes on CI runners. @tab-bottlenecks isolates the remaining architectural bottlenecks and the concrete path toward sub-30 s cold self-hosting.

#figure(
  scope: "parent",
  placement: top,
  booktable(
    columns: (1.70fr, 0.90fr, 0.95fr, 0.80fr),
    align: (left, right, right, right),
    header: ([Subsystem and Workload], [Before], [After], [Speedup / #sym.Delta]),
    rows: (
      (
        [Single-pass acyclic e-graph vs. 3-round fixpoint (64 iters, 198-inst loop)],
        [704.7 ms],
        [*77.9 ms*],
        [*9.05#sym.times*],
      ),
      (
        [Backwards linear-scan RA vs. full coalescing RA (400 blocks, 3,653 ops)],
        [9.03 s],
        [*2.87 s*],
        [*3.14#sym.times*],
      ),
      (
        [Fast tier vs. Optimizing tier on 3.8k / 19k inst functions (76k in 742.5 ms)],
        [11.42 s / 38.08 s],
        [*52.1 ms* / *150.1 ms*],
        [*219#sym.times* / *254#sym.times*],
      ),
      (
        [Deforested cold selector coverage on real Rust `std` (4,292 cold fns)],
        [49.0% (2,105)],
        [*86.8%* (3,724)],
        [*+37.7 pp* (98.1% non-EH)],
      ),
      (
        [Parallel Mach-O linker (8,000 fns / 63.4 MiB, 8w #sym.arrow.r 8w / 16w)],
        [9,068.7 ms],
        [*1,239–1,721* / *968–1,470 ms*],
        [*5.27–7.32#sym.times*],
      ),
      (
        [— Relocation patching / 256-way radix ICF / parallel BLAKE3 UUID (8w)],
        [2.82 s / 1.23 s / 3.95 s],
        [*21.8 ms* / *97.5 ms* / *359 ms*],
        [*129#sym.times* / *12.6#sym.times* / *11.0#sym.times*],
      ),
      (
        [Self-hosted optimizing AOT on cold `hello` smoke (18c Mac)],
        [35.1 s],
        [*4.1 s*],
        [*8.56#sym.times*],
      ),
      (
        [Self-hosted cold workspace front-end check (4,155 files, 18c Mac)],
        [802 s],
        [*404 s*],
        [*1.99#sym.times*],
      ),
      (
        [Real-`std` standalone AOT canary (4,648 fns, 3.45 MB Mach-O, 4w)],
        [—],
        [*5.21 s* (0 stubs)],
        [Native exit verified],
      ),
      (
        [Compiler `rustc` elimination (source tree and release CI)],
        [Stage-0 `rustc` + 3 sites],
        [*0 sites* · pure Blaze CI],
        [Hard-zero gate],
      ),
      (
        [Compiler integration test consolidation (1,699 identical test cases)],
        [310 bins · 88 GB · \~975 s],
        [*17 bins* · *5.9 GB* · *146.5 s*],
        [*6.6#sym.times* · $-93.3\%$ disk],
      ),
    ),
    text-size: 7.9pt,
  ),
  caption: [
    *Measured compiler throughput, parallel linking, and self-hosting results (#status-tag("Measured")).* Every row reflects direct harness measurements on unmodified workspace crates and real Rust `std`.
  ],
) <tab-eval-perf>

#figure(
  scope: "parent",
  placement: top,
  booktable(
    columns: (1.15fr, 1.85fr, 0.50fr),
    align: (left, left, center),
    header: ([Current Bottleneck], [Root Cause and Concrete Engineering Path], [Status]),
    rows: (
      (
        [*Unwind landing pads in deforested cold selector*],
        [496 of 568 remaining real-`std` bailouts are exception-handling landing blocks; wiring unwind pads lifts cold fast-path coverage from 86.8% toward \~98%],
        status-tag("Target"),
      ),
      (
        [*21 open replacement switches*],
        [Complete the three remaining architectural switches—in-node regions, unified ready-set task driver, and module-cell name resolution—retiring legacy crate-wide paths],
        status-tag("Target"),
      ),
      (
        [*Remaining `std` hygiene migration*],
        [100 of 260 workspace crates remain on the shrinking legacy-`std` ratchet; finish migrating all internal collections to zero-stored-allocator contextual allocation],
        status-tag("Target"),
      ),
      (
        [*x86-64 and Windows backend parity*],
        [AArch64 currently leads on deforested instruction selection and pure-SSA machine IR; extend full fast-path and witness-table parity to x86-64 and Windows MSVC],
        status-tag("Target"),
      ),
      (
        [*Full-workspace cold AOT under 30~s*],
        [Combine witness-table generics (collapsing 11#sym.times monomorphization), \~98% deforested cold isel, Kahn+LPT LTO, and persistent ABI-keyed NVMe stores],
        status-tag("Target"),
      ),
    ),
    text-size: 7.9pt,
  ),
  caption: [
    *Remaining bottlenecks and projected path to sub-30 s cold self-hosting.* Engineering targets are explicitly separated from empirical measurements.
  ],
) <tab-bottlenecks>

// ============================================================================
// 7. OBJECTIONS, REPLIES & FUTURE ARCHITECTURAL DIRECTIONS
// ============================================================================
= Objections, Replies, and Future Architectural Directions

Seven objections from the Rust, Python, and systems communities frame the open engineering work.

#objection(
  1,
  [Ecosystem Fragmentation vs. Strict-Superset Evolution (Rust Community)],
  [Extending Rust with contextual capabilities (`using alloc`), lexical regions, effect rows, and a custom standard library (`bstd`) risks forking the language, splitting `crates.io`, and bypassing the Rust RFC consensus process.],
  [Blaze never forks ordinary Rust. Every standard `Cargo.toml` and `Cargo.lock` ecosystem crate compiles under strict backward-compatible pinned-nightly semantics (refusing only known `rustc` soundness holes) with zero source modifications. Blaze's extensions live strictly behind an opt-in edition (`blaze-2026.11`), while `bstd`'s `#![no_std]` battery cores expose thin `std` compatibility bridges so downstream projects adopt capability discipline incrementally rather than all at once. Far from fragmenting Rust, a working strict superset acts as a high-velocity empirical proving ground: ideas that would otherwise spend five years in RFC debate—zero-stored-allocator containers, verified SFI proc macros, witness-table cold generics—are tested against 3.8M lines of production code and validated by differential fuzzing against nightly `rustc`.],
  [Maintain continuous automated differential fuzzing of Blaze's front end, borrow checker, and optimizer against pinned nightly `rustc` across full flagship workspaces (`reth`, `tempo`, `ripgrep`), and publish progressive adoption guides bridging standard `std` crates onto `bstd`.],
)

#objection(
  2,
  [Vertical Ownership ("NIH Syndrome") vs. LLM Hill-Climbing Sovereignty],
  [Owning the compiler front end, non-LLVM backend, parallel linker, standard library, Git engine, compression, post-quantum cryptography, SFI verifier, and proof kernel duplicates decades of collective investment in LLVM, `rustc`, and third-party libraries—creating an unsustainable maintenance burden.],
  [The adage "never reinvent the wheel" was an economic optimization for a *human-bandwidth-scarce era*. When LLMs can continuously hill-climb against tight, machine-checkable ground-truth oracles—RFC bit-exact test vectors, Lean 4 proofs, planted-bug deterministic simulations, differential fuzzers, and single-core hardware-floor benchmarks—*the scarce resource inverts*. Writing and refining clean `#![no_std]` Rust is abundant; what stalls progress is waiting on third-party vendor roadmaps, opaque #box[C/C++] black boxes, ABI freeze politics, and cross-layer glue. LLVM cannot do Rust-specific item-granular JIT caching or ephemeral Zero-ABI without tearing up its architecture; `libc` cannot expose zero-copy `io_uring`/RDMA/APFS floors cleanly; external C libraries break hermeticity and deterministic simulation. Moreover, Blaze's three-layer contract (@tab-three-layer) shrinks backend complexity by an order of magnitude because explicit types and check-time lints own layout and aliasing—allowing a compact pure-SSA AArch64 backend to match LLVM on `blaze-zstd` (0.96–1.01#sym.times) while letting LLMs optimize end-to-end across every layer in one commit.],
  [Close full microarchitectural and deforested fast-path parity on x86-64 and Windows MSVC, automate continuous hardware-floor hill-climbing loops across compression, networking, and linking benchmarks, and retire the remaining 100 legacy-`std` crates.],
)

#objection(
  3,
  [Why Leave Python When LLMs Write Python Effortlessly? (Python & AI Community)],
  [Python and TypeScript dominate scripting, data science, and AI orchestration because they offer instant notebooks, rich libraries, zero ceremony, and effortless LLM generation. Why would dynamic-language teams or coding agents ever adopt a strict systems language?],
  [Python's enduring magic was never dynamic typing or slow interpretation—it was *zero-wait interactive velocity* (edit, run, inspect in milliseconds). That velocity comes with two compounding taxes that worsen in the LLM era. First, the *two-language cliff*: every prototype that succeeds eventually hits latency, memory, concurrency, or GPU/networking walls and must be painfully rewritten in C++, CUDA, or Rust. Second, the *weak-oracle tax*: dynamic languages defer type, memory, concurrency, and schema errors until runtime, forcing LLMs into slow, probabilistic trial-and-error loops against partial test suites. Blaze eliminates both taxes at once: item-granular caching (4.69 ms warm checks, 24–39 ms edits), lazy JIT execution, a persistent Rust REPL, structured `blaze-tab`/Parquet data flow, and native CPU/GPU compute give developers *Python's exact interactive feel* while handing LLMs an instantaneous, deterministic, machine-checked type and proof oracle that catches whole classes of defects before execution—with zero rewrite cliff when scaling to bare metal.],
  [Unify interactive JIT REPL cells, structured shell pipelines (`blaze-shell`), and live notebook-grade inspection over one typed `blaze-api` core so exploratory data, AI orchestration, and systems programming share one zero-cliff substrate.],
)

#objection(
  4,
  [Lazy JIT & Witness Generics vs. Predictable Peak Latency and `rustc`+Cranelift+`mold`],
  [Slot-based lazy compilation and witness-table indirection introduce cold-start jitter and indirect dispatch—undermining Rust's predictable ahead-of-time performance—while `rustc` paired with Cranelift and `mold` already accelerates debug builds.],
  [Pairing `rustc` with Cranelift and `mold` still compiles at *crate granularity*, still suffers the 11.0#sym.times eager monomorphization blowup (781,591 instances from 70,925 bodies), still discards volatile RAM caches on restart, and still relinks whole binaries after one-line edits. Blaze separates interactive cold execution from production hot execution cleanly: lazy JIT and witness-table generics govern the *98% cold development and test path*, delivering millisecond feedback without weakening static checks. Once any specialization crosses 64 calls or carries persisted join-semilattice PGO weight, it promotes atomically to fully devirtualized monomorphic code; standalone AOT export produces zero-stub binaries with ephemeral whole-program calling conventions and parallel linking. Whenever a hot path fails to erase abstraction overhead, Blaze treats it as a compiler defect.],
  [Wire exception-handling landing pads into the deforested cold selector (lifting coverage from 86.8% toward \~98%), measure full-workspace cold self-hosting after complete witness-generic deployment, and gate CI on automated hardware-floor regressions.],
)

#objection(
  5,
  [Explicit Capabilities & Linearity vs. Author Ergonomics and the Borrow-Checker Cliff],
  [Rust already has a notorious learning curve around lifetimes and the borrow checker; adding `using alloc`, lexical regions, effect rows, and linear obligations risks compounding syntactic ceremony and alienating developers.],
  [This critique confuses *accidental ceremony* with *local clarity*, and assumes human keystroke count remains the dominant cost. In conventional Rust, arena allocation forces 65 duplicated container types and viral `<A: Allocator>` generic noise; in Blaze, contextual `using alloc` and lexical `region` bindings *delete* that complexity—yielding 12 zero-overhead canonical containers while keeping ordinary call sites clean. Even more fundamentally, in an LLM-first world, verbose explicit signatures are a *superpower*: LLMs author precise types effortlessly, whereas hidden ambient state, silent fallbacks, implicit panics, and destructive `select!` cancellation are the root causes of nonlocal agentic bugs and impossible code reviews. Locking allocation, effects, and resource discharge locally means both LLMs and human auditors can verify correctness by reading one function.],
  [Complete the remaining phases (3/5–5/5) of workspace migration until zero legacy stored-allocator ADTs remain, and refine compiler diagnostics and automatic `blaze codemod` rewrites so capability fixes apply deterministically in one step.],
)

#objection(
  6,
  [Native AArch64 SFI & Semantic Code DB vs. Portable WebAssembly and Plain Git],
  [Replacing WebAssembly with ISA-specific base-relative AArch64 SFI sacrifices portable binary distribution, while centering a binary transactional Code DB risks alienating Git, pull requests, and standard editor ecosystems.],
  [Both objections mistake a *human transport convention* for the optimal compiler substrate. In a content-addressed build system, *normalized source and IR records*—not compiled machine blobs—are the portable interchange artifact; every host executes native instructions regardless. WebAssembly exacts a permanent runtime, marshaling, and linear-memory tax, whereas Lean-4-verified base-relative AArch64 SFI runs ordinary Rust at native hardware speed with zero `SVC`, zero-instruction 4 GiB `UXTW` masking, and 100% live migration across ARM64 nodes. Likewise, Blaze avoids Git lock-in by treating text files and Git packfiles as a lossless, attested bidirectional projection while giving LLMs and refactorings a zero-disk-write semantic graph that never invalidates proofs or compiled code on renames or reformatting.],
  [Extend the Lean-4 binary verifier specification and base-relative SFI ABI to x86-64 (using hardware masking and CET) and RISC-V, and unify LSP, REPL, and agent queries over one live transactional Code DB view.],
)

#objection(
  7,
  [In-Process Proof Kernel & Formal Methods vs. TCB Inflation and Practical Testing],
  [Embedding a CIC proof kernel, static analyzers, and translation validation inside the compiler couples verification to the toolchain it audits—and risks over-investing in formal proofs where pragmatic testing suffices.],
  [Blaze enforces strict LCF discipline: every tactic, normalizer, octagon analyzer, and search heuristic is *untrusted*. Only the minimal `#![no_std]`, zero-unsafe CIC kernel and Lean-verified binary checker sit inside the Trusted Computing Base, and every verified theorem emits a standalone Lean 4 `.export` certificate independently auditable by an external checker. Crucially, Blaze never treats formal proofs as a substitute for empirical verification: \~99% of assurance comes from cheap structural type safety, and every concurrent, durable, or crash-recovering subsystem remains gated by shrinking deterministic simulation and planted-bug controls (299 invariants, 51 refinements, 13 reference models) proving the oracle catches real faults.],
  [Expand symbolic LIR translation validation from straight-line and simple control flow to certify loop transformations, MemorySSA rewrites, and SIMD vectorization passes end-to-end.],
)

// ============================================================================
// 8. RELATED WORK
// ============================================================================
= Related Work

*Layout and differential data structures.* Blaze uses CuTe's coordinate algebra @cute for tile mappings and TileLang's staged approach @tilelang to layout inference, applying them across banked GPU memory and CPU targets. It uses DBSP-style incremental maintenance @dbsp for Code DB edits over a Daciuk minimal FST. The CAS pairs rateless IBLTs for set reconciliation with systematic RLNC for packet recovery.

*Incremental compilation and build systems.* Adapton @hammer2014adapton, Salsa @salsa2022, and Build Systems à la Carte @mokhov2018build established demand-driven memoization with early cut-off. Salsa powers `rust-analyzer` and `rustc`'s query engine, yet retains mutable dependency graphs in process memory that reset on restart and remain bounded by crate-level compilation units in `rustc`. Nix @dolstra2004nix and Buck2 @buck2_2023 deliver hermetic content-addressed builds at the *package and action* grain. Blaze extends read-list-validated content addressing down to *individual Rust items, trait impl buckets, and position-independent machine-code functions*, relying on the operating-system page cache as its sole cache.

*Alternative systems compilers and linkers.* Zig @kelley2024zig pioneered compile-time metaprogramming, explicit allocators, and incremental binary patching, while Cranelift demonstrated fast non-LLVM code generation and single-pass acyclic e-graphs @fallin2023aegraphs as a practical alternative to multi-round equality saturation @willsey2021egg. Blaze adopts the acyclic e-graph insight while preserving full Rust semantics (including borrow checking and `std`), unifying JIT and AOT under one machine-code record format, and eliminating stored allocator pointers via contextual capability allocation and lexical regions. Blaze's parallel AOT exporter directly adapts `mold`'s concurrent linking architecture @ueyama2022mold inside a `#![no_std]`, zero-unsafe, deterministic core.

*Witness-table generics and polymorphization.* `rustc` briefly explored limited polymorphization before retiring it due to modest reductions on trait-heavy code. Swift @swift2019abi achieves separate compilation and compact binaries via runtime witness tables and reabstraction thunks. Blaze combines Swift-style witness tables—including dynamically stack-allocated by-value generic locals—for the 98% cold path with runtime invocation counters and join-semilattice PGO profiles that promote hot instantiations to fully devirtualized, monomorphic optimized code.

*Software fault isolation and sandboxing.* Native Client @yee2009nacl pioneered statically verifiable SFI; WebAssembly @haas2017wasm achieved portable sandboxing at the expense of a secondary ISA, linear-memory mismatch, and runtime overhead. Lightweight Fault Isolation @yedidia2024lfi and Monocle @monocle2025asiaccs showed that hardware-assisted AArch64 addressing modes and data-flow masking reduce SFI overhead to near zero. Blaze embeds both policies inside a Lean-4-verified `#![no_std]` binary checker paired with a capability broker, replacing WebAssembly for pure-Rust macros, build scripts, and live-migratable actors.

*Formal verification and deterministic simulation.* CompCert @leroy2009compcert, Alive2 @lopes2021alive2, Verus @lattuada2023verus, and Lean 4 @demoura2021lean4 define the state of the art in verified compilation and Rust verification; FoundationDB @zhou2021foundationdb established deterministic simulation as the gold standard for durable systems; FBIP @lorenzen2023fbip demonstrated in-place functional lowering; and Octagons @mine2006octagon alongside Size-Change Termination @lee2001sct provide decidable relational and termination proofs. Blaze synthesizes these techniques into one incremental Proof-Carrying Code @necula1997pcc pipeline—embedding a zero-unsafe Lean-4 CIC kernel directly in the compiler, gating every invariant with planted-bug controls, and requiring deterministic simulation for all concurrent and durable code.

// ============================================================================
// 9. THREATS TO VALIDITY & CONCLUSION
// ============================================================================
= Threats to Validity and Conclusion

The Apple Silicon warm and clean-cold results cover a package check. The Linux ARM64 canary records a self-hosting and publication milestone. The Code DB, spill, storage, and linking results characterize the named fixtures, including their key distributions, packet loss, register pressure, or padded layout. GPU layout and schedule proofs establish the stated structural properties. The SFI fuel check bounds charged execution independently of wall-clock speed.

*Threats to validity.* Three caveats bound interpretation of our evaluation. First, `blaze-zstd` and startup benchmarks were measured on Apple Silicon (M5 Max), where Blaze's V3 pure-SSA AArch64 backend is most mature; x86-64 and Windows MSVC targets build and pass CI cross-checks but do not yet match AArch64's deforested fast-path coverage or microarchitectural tuning. Second, `blaze-zstd` exercises compute- and branch-intensive compression workloads rather than a full SPEC-style suite; broader full-binary evaluations (`reth`, `tempo`, `ripgrep`) remain ongoing. Third, earlier measurements from before the November 2026 bottom-layer rewrite are deliberately excluded from @tab-eval-inc–@tab-eval-perf so architectural generations are never conflated. Finally, Blaze remains under active engineering: 21 replacement switches remain open, 100 of 260 crates remain on the shrinking legacy-`std` ratchet, macOS hypervisor execution remains gated behind explicit opt-in pending further anonymous-memory hardening, and three external tool pins remain pending.

*Conclusion.* Blaze demonstrates that owning the Rust stack vertically—from explicit capability allocation and `#![no_std]` zero-LCD libraries down to item-granular content-addressed storage, witness-table generics, deforested non-LLVM code generation, Lean-4-verified native SFI, and an in-process CIC proof kernel—breaks both the historical split between Python-class velocity and Rust-class performance and the legacy dependence on opaque third-party vendors. In an era where autonomous agents can hill-climb across every layer against deterministic oracles and hardware-floor benchmarks, vertical sovereignty is no longer an indulgence; it is the precondition for continuous optimality. By treating every build artifact as an immutable, verify-once function of normalized content read directly from the OS page cache—and holding hardware-floor efficiency as a first-class compiler invariant—Blaze already achieves sub-5 ms warm checks, 24–39 ms incremental edits, LLVM-competitive AArch64 throughput on `blaze-zstd`, and 100% `rustc`-free self-hosted releases, establishing a clean, sovereign, zero-cost primitive for LLM-authored systems software.

// ============================================================================
// REFERENCES
// ============================================================================
#v(0.2em)
#set heading(numbering: none, outlined: true)
#set text(size: 7.0pt)
#set par(leading: 0.40em, spacing: 0.22em, first-line-indent: 0pt)
#show bibliography: set grid(row-gutter: 0.35em)
#bibliography("refs.bib", title: [References], style: "ieee")
