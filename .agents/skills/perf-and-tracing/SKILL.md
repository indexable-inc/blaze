---
name: perf-and-tracing
description: "How a slow thing is found and fixed: open your third eye to the literal silicon & speed-of-light floor on any hardware given — design zero-cost sans-IO cores so the exact same codebase hits the literal speed-of-light floor (min RTTs, 0-RTT UDP+FEC/overlapped prefetch, single-flight streams, wire bytes) and silicon floor (commodity NIC -> `io_uring` `SEND_ZC`/GSO / `AF_XDP` -> ConnectX `mlx5` Direct Verbs/`BlueFlame` MMIO/1-sided RDMA on lossy switches -> ZNS/NVMe-oF/CXL/SME2/GPU/SmartNIC, pre-registered zero-copy DMA/NVMe, HW SIMD/crypto, L1/L2 cache-line-dense SoA, zero stray syscalls/allocs) instead of defaulting to generic TCP/HTTP/tarballs/kernel copies/scalar loops; explicitly call out which exact hot-path bottleneck (inline line-rate BLAKE3+FEC, `IXTP01` framing, hardware SFI/bounds, CAS lookup) wins on custom FPGA/SmartNIC or custom ASIC AND the concrete scale threshold where it pays off; **`.orc` empirical telemetry & scaling verification:** verify algorithmic scaling via `perfladder` (Theil-Sen slope `α̂ <= 1.15` for per-body/per-item hot paths, `α̂ <= 1.35` otherwise, Amdahl serial fraction `s`), run interleaved `AB`/`BA` causal tests with `BF10` via `blaze run -q -p scripts --bin swarm -- ab --rev-a <A> --rev-b <B> --pairs <N> --cmd <shell>`, record every real build/bench to `tools/orc/kpis.tab` via `scripts --bin swarm -- kpi record` + check BOCPD changepoints via `kpi report`, calibrate priors via `scripts --bin swarm -- calibrate` (`tools/orc/{priors,machines}.tab`, Brier score), run `<30s` inner oracles (`canary_ladder`, `smith`, `perfladder`), and flag any **>50% speedup** opportunity with **`🚨`**; a span names every stretch of worker time, `self_cpu_ns` is filled, and `.blaze/profile.txt` plus stack samples answer which item took the time; before tuning, compare against the physical floor and replace flawed architectures/protocols clean-slate (single-flight framed streams, content-addressed Bloom/batch deltas, speculative multi-source racing + proactive cancel, cooperative BDP work-stealing, Kahn forward-wake DAGs + LPT heaviest-first scheduling to eliminate fixed-batch/wavefront stragglers, zero-copy wire layouts); eliminate phase barriers (`Max`, never `Sum`); and quote before/after from spans (cold/warm/incremental + per-core). Querying the profile to find out why a build did what it did is the `debugging` skill. Load before investigating anything slow, optimizing anything, designing or rethinking protocols/transports/storage/kernels, scheduling pipelines/IO/caches, adding tracing, or making a speed claim."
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

**Mandatory `.orc` Mathematical Execution Gate (`blaze run -q -p scripts --bin swarm` +
`tools/orc/{priors,kpis,machines}.tab`):** Minimize long-horizon expected completion time across
compiler dev, CI/releases, debugging, and agent orchestration — NEVER fake timeouts or duration
estimates in prose (`timeout 300s`, `"~10m"`). Before ANY `> 2 min` build, test, bench, CI, deploy,
or skip/deferral, run `blaze run -q -p scripts --bin swarm` (`validate <plan.orc>`, `start
<plan.orc> --bg --no-ui`, `updates <run_id>`, `status <run_id>`, `abort <run_id>`, `calibrate`, `kpi
record`/`report`, `ab`) backed by `tools/orc/{priors,kpis,machines}.tab` (layered under
`~/.blaze/orc/{history,kpis}.tab`) and cite the `.orc` receipt. (1) **Bellman Fix Amortization
(`J(a) = E[T_now] + γ·N_siblings·E[T_recur]`):** Model non-trivial fixes in `.orc` (`fix "..."` with
`five_whys`, `sibling_sites: measured(N, from: "blaze query ...")`, `t_recur`, `gamma: 0.9`) so
long-horizon math biases structurally toward root-cause/type/PL/lint fixes over point patches. (2)
**Outer-loop gate, `forbid(bin, mode)` (`P = 0`), Bayesian `at <t>` checkpoints & fast-loop-first:**
Gate every `> 2 min` command on empirical `from_history("<job_key>")` priors and `E[T] = T /
P(pass)` — never launch a long command with low or zero `P(pass)` when a cheaper falsifier or fix
lowers `E[T_done]`. **Memoize `forbid(bin, mode)` traps (`P = 0`):** once a `(bin, mode)`
combination is known broken/dead, record it in `.orc` history immediately so no lane burns minutes
on `E[T] = ∞`. **Fix the broken fast inner loop instead of routing around it:** when a ~2m fast
inner loop (lazy-JIT build, targeted unit/DST test) breaks, fix that fast inner loop directly rather
than routing around it with a 10× slower outer loop (`--aot-experimental`, full workspace rebuild,
or remote CI). **Attach explicit Bayesian `at <t>` survival checkpoints:** every `> 2 min` run
declares concrete `probe every ...` + `stop_when:` + `at <t>` checkpoints to verify live
spans/progress or abort and pivot early. (3) **Geometric Bug Posterior (`E[bugs_left] >= 2`) & `<
30s` Inner Oracles (`canary_ladder`, `smith`, `perfladder`):** After fixing any bug in a `> 5m`
outer loop (cost `T_out`), assume posterior `E[bugs_left] >= 2` (never `0` / "last bug"). With `K =
E[bugs_left] >= 2`, re-entering the slow outer loop directly costs `(K + 1) * T_out`, whereas
running/expanding `< 30s` inner oracles (`blaze test -p blaze-ladder --test canary_ladder`, `smith`,
`perfladder`, or a targeted unit/DST repro) costs `T_oracle + K*t_in + T_out << (K+1)*T_out`. Always
run 5-Whys to find the failure class and run/expand the `< 30s` inner oracles covering the remaining
surface BEFORE re-entering the slow outer loop. (4) **Parallel / Capped-Core Side-Check Rule, `🚨`
>50% Speedup Alerts & Empirical Calibration:** Run any capped-core falsifier or disjoint task `a`
(isolated temp worktree, seam audit, or next-wave staging) in parallel with a slow build whenever
`E[T_done | a] < E[T_done | wait]` (i.e. `p * T_saved > (1 - p) * C_contention`); NEVER skip on a
binary "0 CPU" taboo or vague conflict risk — skip/defer ONLY with an `.orc` witness of a concrete
`(worker, file)` / data dependency OR `E[T_done | a] >= E[T_done | wait]` (`agents-are-a-cost`,
`every-command-has-a-timeout`, `pipeline-dont-barrier`). Flag any **>50% speedup** opportunity
(e.g., Amdahl moldable core/machine reallocation via `tools/orc/machines.tab`) with **`🚨`**. Log
every real run to `tools/orc/kpis.tab` (`scripts --bin swarm -- kpi record`) and calibrate forecasts
with `scripts --bin swarm -- calibrate` (Brier score & bias factor). (5) **No-reset recovery:**
recover from failures in place — fix the failing seam, drop only the failing branch from a batch, or
repair the broken local binary via local recovery (`blaze-builds-blaze`) — rather than throwing away
valid work, wiping warm caches/worktrees, or waiting hours on slow remote CI. **Fail-Fast by Cost
Order (Cheapest Falsifier First) & Tightest Loop (`µs/ms -> ms -> s -> min`):** In every pipeline —
compiler phases, CI/release workflows, network/storage protocols, test suites, and agent edit-verify
loops — order checks strictly by ascending cost (**µs/ms graph/hash/schema/version/pin/flag
invariants -> ms syntax/signatures/wire framing -> sub-second deterministic checks (`zig build test`,
`blaze test`, formal/soundness checkers) -> s targeted unit/DST/check -> min full
build/release/real-project run**) so cheap invariants fail at millisecond 0 instead of burning
minutes on pre-test LLM diff reviews. **Never hide a cheap check behind an expensive stage** and
never pay for a huge loop (`std` compile, full workspace check, standalone AOT/release binary) when
a smaller loop (`#![no_std]` fixture, single-crate test, filtered unit/DST/E2E check) proves the
exact seam in ms/s; escalate only *after* cheaper falsifiers and the tight loop are green. If
verifying a single change takes minutes, STOP immediately and build a faster loop first — **even
when doing so requires a substantial rearchitecture up front**. Reach for `blaze repl`/`blaze eval
--session`, `blaze query` (`sigs`/`fields`/`item`/`callers`/`deps`/`rdeps`/`tests`), `blaze
inspect`, `blaze codemod`, and `blaze prof` before grepping or paging large files; emit local
Mach-O/ELF `N_SECT` function symbols so `sample`, `nm`, `objdump`, and `lldb` work out of the box,
write clean textual IR dumpers (`mfmt`), and wire single-function diff/regression harnesses before
grinding.

## soa-for-parallel-vecs (rule 95)

Never pass or store bundles of three or more equal-length parallel `Vec` columns indexed by the same
entity/node/block/row id, nor `K` separate same-type vectors for fixed-`K` partitions, nor
`Vec<Vec<T>>`, nor parallel `Vec<bool>`/`Vec<u8>` flag columns. Separate parallel vectors duplicate
`(ptr, len, cap)` headers, multiply allocator traffic and power-of-two doubling waste, and repeat
bounds checks on every column access. Reach for the canonical 0-byte-stored-allocator `using alloc:
Alloc<'_>` data-oriented primitives (migrating existing `Unmanaged*`/`Frame*`/`A*` duplicates toward
them; never adding new duplicates, see `docs/plan/design/using-alloc-unification.md`): (1)
**`Soa<C>`** (+ `soa!` + `BrandedIdx<'len>` / `with_soa_branded` / `with_soa_cols!`) — 16 B header,
1 alignment-sorted slab, single length proof; (2) **`Buckets`** (`BucketCounts` / `BucketBuilder`) —
1 contiguous backing buffer + `[u32; K]` section ends instead of `K` separate vectors; (3)
**`Lists`** — flat CSR replacing `Vec<Vec<T>>`; (4) **`BitCol` / `SmallTagCol`** (wired into
`BrandedBitCol`), **`bstd::packed_flags!`** for bitflags, and **`archetypal!`** for heterogeneous
enum tables. Keep separate vectors only for genuinely different-length append logs, and wrap those
in narrow push-only/drain-only views (`narrow-collection-views`).

See [docs/plan/design/using-alloc-unification.md](../../../docs/plan/design/using-alloc-unification.md).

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

**3-Layer "Author/Lints vs Optimizer" Contract:** Keep strict ownership boundaries between source
authoring/checking, deterministic abstraction erasure, and silicon lowering: (1) **Author +
types/lints own layout, effects, and algorithms:** express data layout (`#[repr(soa)]`, `Soa<C>`,
`Buckets`, `Lists`, `BitCol`), purity and effects (`#[blaze::pure]`, explicit `using` capabilities,
`#![blaze::sans_io]`), explicit allocation (`using alloc: Alloc<'_>`, `region`), and algorithmic
complexity directly in source and types. Never ask the optimizer to guess data layout or rescue bad
imperative code — enforce layout, effect, allocation, and algorithmic discipline at check time via
types and deny-by-default lints (`type-then-lint-then-rule`), and surface hot optimization blockers
via PGO-guided diagnostics (`blaze-lint::pgo`, `pgo-by-default`) instead of adding slow, brittle
heuristic heroics to the optimizer. (2) **Write high-level functional composition; the optimizer
guarantees zero cost:** prefer pure, high-level expressions (`.iter().map`/`.filter`/`.fold`,
`zip_exact`, associative `reduce`, `machine`, `#[repr(wire)]`, `Soa`+`Idx` transforms;
`sans-io-cores`) whose abstraction the optimizer deterministically erases — `defunc`, inlining,
SROA, `PURE` hoisting, `stream_fusion`, `bce_hoist`, and TCO — down to the same tight IR as
hand-lowered scalar code. When high-level functional code fails to erase cleanly, fix the
deterministic erasure pass in the optimizer rather than regressing first-party code to brittle
hand-unrolled imperative loops (`own-the-language`). (3) **Optimizer alone owns silicon lowering:**
register allocation, SIMD/GPU vector width (`NEON`/`SVE`/`SME2`/`AVX`), loop unrolling, and
instruction scheduling belong in the compiler (`blaze-lir` / `blaze-emit`), not hand-tuned in user
code (outside isolated hardware-floor `bstd`/driver escape hatches where no portable abstraction
exists, `hardware-floor-bstd`). Keep automatic layout/allocation rescue passes (auto-SoA,
heap-to-stack) cheap and bounded strictly as a safety net for third-party `crates.io` code — never
as a crutch for first-party code.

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
