---
name: perf-and-tracing
description: "Load before investigating anything slow, optimizing compilers/kernels/protocols/storage/caches, scheduling pipelines, adding tracing, or making a speed claim. Covers L1-cache-first & silicon-floor OOD discipline (128 KiB L1D / 192 KiB L1I / 128 B lines, scratch slabs, frontier @prefetch, batch-8 MLP, 8 B/inst SoA IR, hot/cold L1I, LDNP/STNP, 512-bit SME2/zero-copy GPU, zero-ABI IPRA, NOP-patched guards, lazy speculative compilation, Futamura specialization, transitive-ValId incremental execution), hardware-floor/speed-of-light analysis, .orc perfladder/AB-BA/kpi calibration, and span-grounded profiling."
---

# Performance and tracing

## Fast hill-climbing

1. **Sample immediately.** When any compiler phase or command exceeds 5 s (warm run > 100 ms),
   capture `sample <pid> 8` and `blaze --stats` for the same workload. Fix the frame with the
   highest measured self time first. Reprofile after each fix. Never stack unprofiled PRs.
2. **Iterate on Stage-2.** Once Stage-2 works, run `"$STAGE2" build -p blaze-cli` incrementally
   after each edit (`$STAGE2` points to that executable). Use the rebuilt CLI for the same ~10 s
   workload, e.g. `blaze check -p blaze-cli --stats` or a ripgrep check with `--stats`. Run the full
   Stage-0 → 1 → 2 → 3 bootstrap once, only for final verification and pinning.
3. **Prevent O(items × workspace).** Every verified record handle exposes its precomputed
   `ContentId`. Use it for keys and fingerprints without rehashing raw record bytes. Explicit crate
   or session parent types own shared immutable caches and snapshots. Bodies and items borrow them.
   Gate per-body and per-item hot paths with `perfladder` in `< 30s`. Compare `N = 10` vs `N = 100`
   at fixed item size. Assert `α̂ <= 1.15` and `O(1)` bytes per item for both hashing and outlining.

For JIT stalls, sample during Tier-0 compilation. A capture confined to `check_for_start`
cannot identify a later build stall. In the `--stats` top-function tables, `regular(n=…)`
counts successful ordinary builds. The totals cover checked-body lowering (`air`),
verification and address-use scanning (`address_scan`), and direct selection or LIR
materialization (`stage_b`). JIT `serve` sums per-demand latencies, which can overlap.
On the `run jit` line, `wave_resumed_jobs` counts speculative jobs begun after a
partially scanned parent regained credit. Zero is omitted. Cached and skipped
edges do not count. Compare with `need_rpcs`, `serve` and wall time to assess impact.

Check the sample's `Process` and `Path` before attributing a stall. When running under
`/usr/bin/time`, sample the Blaze compiler process directly. The wrapper only waits.
In `lower_top`, `fact_consts` and `fact_statics` are inside `table_facts`. The separate
`consts` timer measures constant pulls during make. `vtables` and `seal_reads` are inside
`resolve_refs`. `ref_retries` counts resolution retries and `ref_fills` measures the work
between attempts, including any nested owner checks. Avoid adding overlapping times.
For a `type_record` peak from `Check`, `peak_rounds` and `round_time` report the
slowest owner's inference rounds and their total duration. The difference from
that owner's peak includes fills between rounds and work outside inference.

## L1-Cache-First & Silicon-Floor OOD Discipline

Design compilers, IRs, runtimes, and emitted binaries around Apple Silicon's literal cache geometry
(**`128 KiB` L1D**, **`192 KiB` L1I**, **`128 B` cache lines**) so hot working sets never spill to
L2/DRAM and execution never pays legacy ABI or interpretation taxes:

1. **L1D residency & memory-level parallelism (MLP):**
   - **Reusable per-core `128 KiB` L1D scratch slabs:** reset in `O(1)` per item/function so hot
     passes reuse warm L1D lines with zero heap churn or cross-core cache-line bouncing.
   - **`8 B/inst` compact SoA IR:** pack instructions, operands, and side metadata into dense SoA
     arrays so an entire hot function fits inside a handful of `128 B` cache lines.
   - **Frontier `@prefetch` + batch-8 MLP lookups:** issue `PRFM PLDL1KEEP` (reused structures) or
     `PRFM PLDL1STRM` (streaming scans) along the frontier and batch 8 independent lookups together
     to saturate hardware load/store queues instead of serial pointer chasing.
   - **`LDNP` / `STNP` non-temporal streaming:** stream write-once or cold-read buffers (object/CAS
     emission, bulk copies, cold logs) past L1/L2 so bulk I/O never evicts hot L1D working sets.
2. **L1I residency & zero-overhead execution:**
   - **Hot/cold L1I partitioning:** keep hot fast paths contiguous within `192 KiB` L1I and split
     panic, diagnostic, and slow recovery paths into cold sections.
   - **Zero-ABI IPRA:** run interprocedural register allocation across internal calls to eliminate
     caller/callee-save spills and ABI register shuffles.
   - **`NOP`-patched guards:** emit zero-branch-cost speculative fast paths patched in-place only on
     deoptimization or invariant invalidation.
   - **Lazy speculative compilation & Futamura runtime specialization:** compile and specialize hot
     code paths on demand with known runtime constants/types instead of paying upfront generic codegen
     or dispatch overhead.
3. **Bandwidth-bound offload & incremental execution floor:**
   - **512-bit SME2 / zero-copy GPU offload:** lower bandwidth- or compute-bound dense kernels onto
     512-bit SME2 streaming vectors or zero-copy unified-memory Metal/GPU compute whenever scalar/NEON
     saturates CPU issue width or memory bandwidth.
   - **Transitive-`ValId` incremental execution:** key compiled artifacts and pure evaluation steps by
     content-addressed transitive `ValId` digests so untouched subgraphs skip both recompilation and
     re-execution.

## Full-send curriculum & <100 ms budget

Follow [docs/full-send-speed-playbook.md](../../../docs/full-send-speed-playbook.md) after HC13. Stage 1 runs `perfladder --suite fn-curriculum` (`F0–F6`, `<5 s`).
Stage 2 runs `perfladder --suite crate-curriculum` (`C0–C5`) and `tasks converge` (245 crates, leaf-first). Stage 3 verifies `bootstrap_fixpoint` (`Stage-0..4`) and exact-tree Mac smoke.
Stage 4 runs `corpus --top 500` (`curriculum`, `check -> build -> test`, triage `fix-queue.json`). Advance only on green.
🔅 Budget `<100 ms` per edit (parse `<5`, ZIR/scope `<10`, typeck/borrow `<20`, LIR+JIT `<15`, store `<10`, patch/launch `<10`, margin `30 ms`). 🧊 Allow `10–60 s` for a cold self-build.
Log paired `AB/BA` in `tools/orc/kpis.tab`. Block merges on `PASS -> FAIL`, `>15%` latency growth or `>25%` peak RSS growth.

## slow-is-p0-traced (rule 16)

Anything slow is a P0 until a span names it, and anything large until the profile says what held it
(bytes by allocator tag, each task's peak, the allocation samples); the trace comes before the fix.
Whenever anything seems slower than it should be or you are unsure why work is taking long,
immediately spin up a subagent to sample/trace it and fix the root cause from first principles
rather than waiting blindly or accepting slowness. **Empirical scaling & causal verification
(`perfladder` + `.orc` `ab`/`kpi`):** Verify algorithmic scaling via `perfladder` (Theil-Sen slope
`α̂ <= 1.35` outside per-body/per-item hot paths, Amdahl serial fraction `s`), prove before/after
speedups with interleaved `AB`/`BA`
causal runs and Bayes factor `BF10` via `blaze run -q -p scripts --bin swarm -- ab --rev-a <A>
--rev-b <B> --pairs <N> --cmd <shell>`, log every real build/bench to `tools/orc/kpis.tab` via
`scripts --bin swarm -- kpi record` (monitoring BOCPD changepoints and Pearl back-door confounders
via `kpi report`), and flag any **>50% speedup** opportunity with **`🚨`**. **Open your third eye —
zero-cost abstractions at the literal silicon & speed-of-light floor across any hardware:** Never
default to generic OS/cloud abstractions (TCP/HTTP/tarballs/kernel copies/scalar loops) or
lowest-common-denominator wrappers when the hardware can do better. Design `#![blaze::sans_io]`
cores with static zero-cost specialization (`using` capabilities, `<T>` strategy parameters,
`comptime`, probed `MachineCaps`/`FsCaps` — zero vtables, zero heap, zero hidden copies) so the
**exact same core code** runs at the literal silicon floor (`<= 10%` of hardware ceiling) on
whatever hardware is present, scaling seamlessly down thin platform/driver seams across the full
hardware ladder: commodity NIC -> `io_uring` `SEND_ZC`/GSO / `AF_XDP` -> ConnectX `mlx5` Direct
Verbs / `BlueFlame` MMIO / 1-sided RDMA on lossy switches -> ZNS / NVMe-oF / CXL memory /
SME2/SVE2/AVX-512 / GPU / SmartNIC/DPU / FPGA / custom ASIC drivers (`hardware-floor-bstd`). Once
the trace shows where time or memory goes, STOP before micro-optimizing the existing hot path and
compare the traced cost directly against the **speed-of-light floor** (minimum RTTs, custom 0-RTT
UDP + FEC, overlapped prefetch, single-flight streaming, wire bytes) and the **silicon/hardware
floor** (kernel-bypass NIC rings, pre-registered zero-copy DMA/NVMe, HW SIMD/SME2/crypto, IPC, L1/L2
cache-line-dense SoA, zero stray syscalls/allocations). **Call out custom FPGA / SmartNIC / ASIC
wins with exact bottleneck & concrete scale threshold:** never silently design only for generic
commodity boxes, and never hand-wave "FPGA/ASIC" without naming BOTH the **exact hot-path
bottleneck** AND the **concrete scale threshold** where custom silicon pays back its NRE + ops cost
over software on commodity/ConnectX boxes: (1) **Niche off-the-shelf accelerators** (ConnectX
`mlx5`/RDMA NICs, NVMe-oF/ZNS SSDs, CXL memory pools, Apple SME2/AMX/GPU) win immediately at **1–10+
nodes** whenever network RTT/PCIe copies, NVMe write amplification, or vector/matrix throughput
bottleneck a single rack. (2) **SmartNIC / DPU / FPGA offload** (e.g. BlueField DPU or
PCIe/bump-in-the-wire FPGA; ~$50K–$500K NRE, months to ship) pays off at **~100–1,000+ nodes** or
**>= 100–400 Gbps/node sustained** when host CPUs still burn **>= 20–30% of cores or memory
bandwidth** after software hits the silicon floor — specifically for **inline line-rate BLAKE3 +
Reed-Solomon/RaptorQ FEC** (wire-speed hash verification & erasure coding before DMA), **`IXTP01`
framing, pacing & zero-copy scatter-gather**, and **inline CAS index / Bloom / cuckoo lookup**
serving cache hits directly from NIC HBM/NVMe-oF P2P DMA without waking host cores. (3) **Custom
ASIC** (~$10M–$50M+ tape-out NRE, 18–36 month cycle) pays off ONLY at **hyperscale / multi-MW fleets
(~10,000–100,000+ nodes, multi-Tbps aggregate CAS/fabric, or >= $50M–$100M+/yr recurring
CPU/power/NIC burn on one frozen primitive)** — specifically for **hardware SFI / bounds &
capability enforcement** (removing software SFI masking and shadow-stack checks for native
multi-tenant execution at memory speed), **hardened multi-hundred-Gbps/Tbps BLAKE3 + FEC + `IXTP01`
fabric/NIC silicon** (<10W/port, sub-microsecond cut-through), or a **content-addressed CAS
storage/CXL controller** performing inline dedup, Merkle verification, and direct RDMA serving at
full media bandwidth. Whenever calling out custom hardware, always quote the measured software floor
(`GB/s/core`, `ns/op/core`, `% CPU`), the exact remaining hardware-bound bottleneck, the winning
tier, and the payback scale threshold. Ask explicitly whether the underlying protocol, data model,
or primitives are fundamentally wrong (`sota-first`): state specifically what clean-slate design
hits a fundamentally lower floor — across lint/checker primitives, incremental caching/indexing vs
brute-force scans, network/CAS protocols (custom 0-RTT UDP + FEC, kernel-bypass NIC rings,
Bloom/batch deltas, speculative multi-source racing, zero-copy frames vs legacy
TCP/HTTP/tarballs/sequential probes), and startup/IPC/execution pipelines — and replace the flawed
architecture outright rather than polishing it. Every command writes that profile through the one
allocator, bstd's one telemetry report (`Report`, `crates/blaze-std/src/telemetry.rs`, end-state.md
D178) and the command's `.blaze/profile.txt`: a new command, path or task kind that writes none is
itself the P0, fixed before its numbers are discussed, and it gets no second accounting or summary
line computed apart from the profile. Every stretch of worker time sits under a span (`cx.span`, or
blaze-trace's `info_span!(target: "blaze", ...)`) that names the work: the macro path for a
proc-macro expansion, the package, version and target kind for a unit, the query and key, the
creator of a scope being waited on. Its own use (time, instructions, allocations, waits) is filled,
so the report (`--stats`) says which item took the time and whether it was busy or waiting. A
sampler stack or a guess from a log is a lead. Whenever proposing or reporting an architectural,
algorithmic, or memory improvement, state what was fundamentally wrong in the old design/primitives
or algorithm (e.g. wrong primitive class, `O(N^2)` rescan, brute-force full-tree scan, multi-RTT
handshake, repeated process/IPC hops, dense matrix over a sparse graph, or repeated per-instance
work) and the exact replacement architecture/primitives/algorithm and its complexity alongside the
before and after spans. **Always label cache state explicitly:** every reported timing, build, test
run, or benchmark MUST state whether it is **cold** (fresh store/target), **warm no-op**, or
**incremental** (naming what was edited), never an unlabeled bare duration. Every throughput or
latency number reported (a benchmark, a commit, a PR, a reply) also names its core count and is
stated per core (`MB/s/core`, `GB/s/core`, `ops/s/core`, `ns/op/core`); an aggregate shows both
(`38.7 GB/s across 18 cores = 2.15 GB/s/core`), never a bare `MB/s` that hides whether the run was 1
core or 18.

## incremental-first (rule 60)

What blaze is for is the shortest time from an edit to its result — on realistic multi-million-line
monorepos, enormous crates, enormous files, and even after a machine restart with nothing running.
**A crate can be arbitrarily big or small: NEVER design cache keys, allocation (bump frames), sharding,
or invalidation at crate granularity.** A 500k-LOC crate must compile, allocate, and invalidate just
as smoothly as 500 1k-LOC crates. When goals conflict, earlier wins strictly: (1) incremental
compile time = fast lints (including incremental tests: only rerun tests whose observed inputs
changed), (2) remote/P2P cache (R2 / LAN peer fetch & automatic cross-worktree sharing), (3) memory
use, (4) cold compile time, (5) non-blocking disk GC, (6) disk use. Optimize for both 128-core
servers (Graviton 5 / EPYC: per-worker bump frames, sharded singleflight, SoA packed arrays, zero
global dep graph in RAM) and typical Apple Silicon Macs, using our full ownership of the language
(`inline for` replacing proc macros, `#![blaze::sans_io]`, `#[blaze::pure]`), `bstd`, ABI, and
non-LLVM LIR/SOTA optimizer (lazy JIT + persisted PGO). **Goldilocks granularity (avoid both
extremes):** never use coarse crate-wide invalidation or crate-scoped bump frames, AND never
fragment into millions of tiny per-AST-node records that explode post-reboot edge loading or die on
R2/HTTP RTT. Use bounded content-sized grains: (a) file outline with item-relative spans so
untouched items in huge files keep identical hashes; (b) per-module export/bloom `Names` cells +
per-item `Head` + inverted `(Trait, SelfShape)` `Impls` buckets; (c) per-body `ItemKey` records
packed into immutable SoA CAS segments (64 KiB–4 MiB) for O(1) R2/LAN range-GETs and zero-reindex
post-reboot `mmap`. A daemon/helper is optional; a restart must never force a re-index.

## pgo-by-default (rule 86)

Performance telemetry closes the loop automatically: seed cold runs with static loop/cold estimates
(`PgoSiteTable::estimate_static`), persist exponentially decayed cross-run `BPG1` profiles across
reboots and worktrees (`PgoSiteTable::merge_decayed`), key JIT code records by PGO tier for
zero-warmup reuse, feed persisted PGO into bottom-up SCC LTO (`blaze-lir::lto`) and Profile-Guided
Linting (`blaze-lint::pgo`), and consume persisted PGO by default in `blaze build`. Use
`bstd::sync::CachePadded` (128B) for contended atomics and `bstd::mem::{SmallVec, GenMap, KindSet,
interp_search_by_prefix}` on hot paths so one code path scales from Macs to 128-core servers.

See [docs/plan/design/auto-perf.md](../../../docs/plan/design/auto-perf.md).

## sharpen-your-tools (rule 88)

Follow the `.orc` mathematical gate (`blaze run -q -p scripts --bin swarm` over
`tools/orc/{priors,kpis,machines}.tab`) defined in `build-and-test`. For performance work:

- **Scaling & causal proof:** gate hot-path complexity with `perfladder` (`α̂ <= 1.15` for per-item
  paths, `<= 1.35` otherwise), verify before/after speedups with interleaved `AB`/`BA` + `BF10`
  (`swarm -- ab`), log runs to `tools/orc/kpis.tab` (`swarm -- kpi record`), and calibrate priors
  (`swarm -- calibrate`). Flag **>50% speedup** opportunities with **`🚨`**.
- **Cost-ordered falsification (`µs/ms -> ms -> s -> min`):** run cheap deterministic checks
  (`< 2 s` Debug `zig build test` / `blaze test`, `canary_ladder`, `smith`, `perfladder`, extracted
  10-line repros) before slow release/benchmark loops — never gate builds/tests on slow pre-test LLM
  diff reviews.
- **Inspect directly:** emit local Mach-O/ELF `N_SECT` symbols so `sample`, `nm`, `otool -tV`, and
  `lldb` work out of the box; reach for `blaze prof`, `blaze query`, and textual IR dumps (`mfmt`)
  before grepping.

## soa-for-parallel-vecs (rule 95)

Avoid bundles of `>= 3` parallel `Vec` columns, `Vec<Vec<T>>`, or `Vec<bool>` flags. Use the
canonical 0-byte-allocator `using alloc` primitives — `Soa<C>` (+ `BrandedIdx<'len>`), `Buckets`,
`Lists` (flat CSR), `BitCol`/`SmallTagCol`, `packed_flags!`, and `archetypal!` — to keep hot data
cache-line-dense and eliminate duplicate headers and bounds checks (full rules in `changing-code`
and `memory-and-data`).

## hardware-floor-bstd (rule 99)

**2040 LLM-First, Zero-LCD, Hardware-Floor `bstd` Philosophy:** Never design `bstd` around a
Lowest-Common-Denominator (LCD) POSIX/portable ceiling. (1) **Zero-LCD Hardware Floor per Target:**
Every platform compiles to its optimal native primitives — **Linux** (`io_uring`
`URING_CMD`/`SEND_ZC`/`RECV_MULTISHOT`/`PBUF_RING`/`IOPOLL`/`RWF_ATOMIC`, `AF_XDP`, Mellanox
`uverbs` RDMA, `FICLONE`, `FALLOC_FL_PUNCH_HOLE`, `getdents64`, KVM), **macOS** (`kqueue`,
`clonefile`, `F_BARRIERFSYNC`, `F_PUNCHHOLE`, `getattrlistbulk`, `F_NOCACHE`, `Hypervisor.framework`
anonymous-only, Metal unified memory), **Windows** (`IOCP`, Winsock `RIO`, `ReFS` extents,
`FSCTL_SET_ZERO_DATA`, `NtQueryDirectoryFile`, `WaitOnAddress`, Job Objects/AppContainer, `WHPX`),
and **Bare Metal / Unikernels** (direct pure-Rust NVMe 64B SQE/16B CQE, NIC rings, MMIO/interrupts).
(2) **Zero-Cost vs Optimal Raw Syscalls:** Build thin static abstractions (`comptime`, probed
`FsCaps`/`MachineCaps`, `using` capabilities — zero vtables, zero heap, zero hidden copies) that
emit identical instructions and syscalls to optimal hand-written platform code. (3) **First-Class
Native Escape Hatches:** Where no lossless portable abstraction exists, expose the platform-specific
primitive directly as a typed capability (`bstd::os::{linux,macos,windows,baremetal}` / `blaze-sys`)
instead of a leaky lowest-common-denominator wrapper. (4) **2040 LLM-First Explicitness:** Favor
strict, verbose, self-documenting types — policy enums (`CopyPolicy`, `BypassPolicy`, `FuaMode`),
strong domain newtypes (`Lba`, `MrKey`, `NumaNode`, `ByteLen`), `#[blaze::linear]` proof/obligation
types, and explicit `using (...)` capabilities — over terse `bool` flags, bare integers, or silent
fallbacks. LLMs handle platform specialization and explicit types effortlessly; ambiguity and silent
degradation are what cause bugs.

See [docs/plan/design/std.md](../../../docs/plan/design/std.md).

## pipeline-dont-barrier (rule 100)

**Open your third eye to barriers — speed-of-light streaming (`Max(stages)`, never `Sum(stages)`):**
Eliminate stop-the-world barriers (`for level in levels`, fixed-size batch wavefronts,
fetch-all-then-run, compile-all-then-link, finish-all-then-upload, sequential probes, multi-RTT
handshakes) across network, disk, CPU, build phases, and agent coordination so idle cores and
blocking RTTs converge to zero whenever dependencies exist only at item, key, or edge granularity.
Apply this across every pipeline domain: (1) **Remote CAS, CI & network protocols (rethink
clean-slate to the silicon & speed-of-light floor):** never default to generic TCP/HTTP, legacy
cache tarballs, sequential probes, or multi-RTT handshakes when the hardware can do better; exploit
kernel-bypass NIC rings (`io_uring` `SEND_ZC`/GSO, `AF_XDP`, Mellanox `mlx5` Direct Verbs /
`BlueFlame` MMIO / 1-sided RDMA on lossy switches), custom 0-RTT UDP + FEC, pre-registered zero-copy
DMA/NVMe, overlapped prefetch while scanning/parsing locally, single-flight framed streams,
content-addressed Bloom/batch deltas, speculative multi-source racing with proactive cancellation,
cooperative BDP work-stealing, and in-flight CAS/index delta pushes as items finish (under bounded
concurrency) instead of uploading only after the whole build or test suite completes. (2)
**Compiler, LTO & parallel DAG phases — beware of stragglers (no fixed batch barriers + LPT
heaviest-first):** Fixed-size batches (such as 4096-item wavefronts) and lock-step topological level
barriers stall every other core waiting on the slowest straggler. Always schedule multi-item
front-end, typeck, codegen, bottom-up SCC LTO, and parallel batch work with continuous Kahn
in-degree ready queues and forward-wake notifications (zero batch barriers: each item wakes its
immediate dependents the moment `in_degree == 0`) **AND** dispatch the heaviest/largest items first
(**LPT — Longest-Processing-Time-first**, ordered by size, IR/AST weight, or prior profile cost) so
tiny items fill the tail gaps instead of one giant straggler hanging off the tail. (3) **Build
scripts, subprocesses, OS IO & agent coordination:** drive independent `build.rs`/macro runs,
directory walks, file reads, `io_uring`/`kqueue`/`IOCP` submissions, and disjoint parallel agent
task DAGs through non-blocking FIFO/LPT queues and readiness rings so CPUs and lanes stay busy while
kernel/disk/socket/peer operations are in flight. (4) **Type-level streaming interfaces (mechanism
over prose):** expose streaming contracts (`Need` parks, `machine` state machines, `#[repr(wire)]`
zero-copy frames, push-only `Sink`/drain-only queue views, per-item callbacks or ready-item
channels) rather than stop-the-world batch signatures (`fn phase(all: Vec<A>) -> Vec<B>`) so callers
cannot accidentally materialize a phase barrier. Synchronize only on a true semantic dependency (an
item's exact inputs, an atomic commit/generation flip, or a user-requested final summary), and
confirm in `.blaze/profile.txt` spans that IO/network waits overlap CPU busy time and tail
utilization stays high instead of stalling behind one straggler.

## author-lints-vs-optimizer (rule 103)

Keep the 3-layer ownership contract (full spec in `changing-code`): (1) authors + types/lints own
data layout (`#[repr(soa)]`, `Soa<C>`), purity/effects (`using`), explicit allocation, and
algorithms; (2) functional composition (`.iter().map/filter/fold`, `zip_exact`, `reduce`, `machine`,
`#[repr(wire)]`) deterministically erases (`defunc`, inlining, SROA, `stream_fusion`, `bce_hoist`,
TCO); (3) the optimizer owns silicon lowering (regalloc, `NEON`/`SVE`/`SME2`/`AVX`/GPU width,
unrolling, scheduling). Keep heuristic auto-SoA/heap-to-stack passes bounded strictly as a
third-party `crates.io` safety net.

## Hot-leaf SOTA checklist (hit >100% of C on attempt #1)

Before writing or optimizing any hot kernel (codecs, parsers, hashers, scanners, schedulers):

1. **Compute the hardware floor first** (`within-ten-percent-of-the-floor`, rule 67): state target
   cycles/byte or `ns/op/core` and verify identical units against the reference (e.g. `zstd -b` /
   `lz4 -b` report decimal `MB/s` = `1e6` bytes/s, not binary `MiB/s`).
2. **Use `blaze-own` / `bstd` primitives from the start**: put zero-bounds-check cursors, bit
   readers/writers, wildcopies (`u128` 16B/32B with `#[cold] #[inline(never)]` fallback so the
   compiler never merges fast paths into `bl _memcpy`), and raw-pointer scanners in `crates/blaze-own/`
   with `// SAFETY:` invariants while keeping `crates/blaze-std/` zero-`unsafe`.
3. **Disassembly gate on build #1**: inspect the release disassembly (`otool -tV` on macOS) of the
   hot leaf function immediately and eliminate any:
   - out-of-line `bl _memcpy` / `bl Vec::try_push` calls inside the inner loop,
   - loop-invariant pointer/limit stack spills (`ldr ..., [sp, #...]`),
   - redundant slice bounds checks inside `while pos <= len.saturating_sub(K)`.
4. **Profile before tuning.** Follow [Fast hill-climbing](#fast-hill-climbing) to confirm the
   bottleneck before changing algorithms. Benchmark back-to-back with the C reference in the same
   host load window.
