# Blaze Agent Guide — Rationale, Architecture & Skill Index

Companion to [AGENTS.md](AGENTS.md). Read on demand for the *why* behind each principle, architecture rationale, tradeoff hierarchy, and domain skill index. Edit both files directly — there is no rules generator.

---

## First-Principles Ceiling (Alien ASI / Agent-Society Standard)

Incremental "2040" thinking still anchors design to human 2026 defaults (text CLIs, legacy ergonomics, crate/file ceremony) and produces polite extrapolations instead of optimal systems. Designing as an unconstrained agent society optimizing purely from physics, information theory, and math surfaces the true ceiling—typed relational/binary cores, item-granular DAGs, and minimal-RTT protocols even when out-of-distribution to human tools, with human-friendly views kept as a thin shell that never weakens agent power. **Guardrail:** never drift into sci-fi vaporware—always execute the shortest real, measurable bridge from today's hardware toward that ceiling.

---

## 1. Why the Five Principles Exist

### 1.1 Math-Driven Decisions (`.orc`)
Prose timeouts ("probably ~10m") and ad-hoc heuristics cause two chronic failures: burning hours on doomed outer loops and deferring safe parallel work out of vague fear. Every $>2\text{m}$ build, test, bench, CI run, deploy, or skip is gated by `blaze run -q -p scripts --bin swarm` (`validate`, `start --bg --no-ui`, `updates`, `calibrate`, `kpi`, `ab`, `open`) backed by `tools/orc/{priors,kpis,machines}.tab`:

- **Bellman fix amortization:** $a^* = \arg\min_a (E[T_{\text{now}}\mid a] + \gamma N_{\text{sib}} E[T_{\text{recur}}\mid a])$. Fixing a bug class via a type, PL construct, or deny lint amortizes across $N_{\text{sib}}$ sibling sites and beats point patches.
- **Forbidden trap set $\mathcal{F}$:** $(b,m)\in\mathcal{F} \iff P(\text{pass})=0 \Rightarrow E[T]=\infty$. Once a `(binary, mode)` combination is known broken, record it in `tools/orc/priors.tab` immediately so no lane wastes minutes retrying it.
- **Geometric bug posterior & $<30\text{s}$ inner oracles:** After fixing any bug in a slow outer loop, assume $E[\text{bugs\_left}] \ge 2$ (never "the last bug"). Run or expand $<30\text{s}$ inner falsifiers (`canary_ladder`, `smith`, `perfladder`, targeted unit/DST tests) before re-entering $>5\text{m}$ loops.
- **Parallel side dispatch:** Run disjoint side task $s$ on $k_s$ cores iff $\hat{p}_s\Delta\hat{T}_{\text{saved}} > (1-\hat{p}_s)\hat{C}_{\text{cont}}(k_s)$ with $\hat{C}_{\text{cont}}(0)=0$. Skip/defer only on a concrete `(worker, file)` / dependency witness or failing the inequality.
- **Local track check vs. mega-batch:** Check an individual track locally iff $\hat{t}_{\text{leaf}} < \hat{q}T_{\text{cascade}}$ rather than folding untested changes blindly into a mega-batch.
- **Interface-Stability Speculative Parallelism:** Never block on upstream merge when interfaces are stable; pin downstream to the exact local branch/commit NOW iff $\hat{p}_{\text{drift}}\hat{T}_{\text{rework}} + \hat{T}_{\text{repin}} < \hat{T}_{\text{wait}}$ and schedule a 1-line repin-to-`main` trigger in `orc` once upstream lands.
- **Parallel fast-mode Codex swarm, no god files & immediate fusion:** Group related tracks into file-disjoint worktrees and delegate coding to `bunx @openai/codex@latest exec --yolo -m gpt-6.3-astra -c model_reasoning_effort=low -c service_tier=fast` (explicitly allowing Codex to spawn its own parallel subagents for independent subtasks; never omit `-c service_tier=fast`). Keep modules `~300–600 LOC` (split proactively before `~1,000 LOC`) so parallel workers stay 100% file-disjoint and fuse with zero merge conflicts. Never gate builds/tests on slow pre-test LLM diff reviews — iterate with `< 2 s` incremental Debug builds in the inner loop and reserve `-Doptimize=ReleaseFast` for the end. Treat work as a continuous task DAG: fuse and land finished disjoint tracks immediately while longer debugging tracks continue rather than blocking on a whole wave.
- **Empirical calibration & speedup alerts:** Log real runs to `tools/orc/kpis.tab` (`swarm -- kpi record`), monitor Brier score $\text{BS}=\frac{1}{n}\sum(\hat{p}_i-y_i)^2$ via `swarm -- calibrate` + `swarm -- open`, and emit `🚨` strictly when $\exists a: (\hat{T}_{\text{cur}} - \hat{T}_a)/\hat{T}_{\text{cur}} > 0.50$.

### 1.2 L1-Cache-First, Silicon Floor & Partition-Invariance Law
Never micro-optimize a broken protocol, tarball pipeline, or phase barrier ($\sum$ instead of $\max$). Write zero-cost `#![blaze::sans_io]` cores that stay within $10\%$ of the hardware and speed-of-light floor across the hardware ladder (commodity NIC $\to$ `io_uring`/`AF_XDP` $\to$ ConnectX `mlx5`/RDMA $\to$ ZNS/NVMe-oF/CXL/SME2/GPU/SmartNIC; explicitly name the hot-path bottleneck and payback scale threshold whenever FPGA/SmartNIC or custom ASIC wins).

- **L1-cache-first & silicon-floor OOD discipline (Apple Silicon `128 KiB` L1D / `192 KiB` L1I / `128 B` lines):** Keep hot compiler working sets and emitted code resident inside L1 instead of spilling to L2/DRAM:
  - *L1D residency & MLP:* reusable per-core `128 KiB` L1D scratch slabs, `8 B/inst` compact SoA IR, frontier `@prefetch` (`PRFM PLDL1KEEP`/`PLDL1STRM`), batch-8 MLP lookups, and `LDNP`/`STNP` non-temporal streaming for cold/write-once outputs.
  - *L1I residency & zero-overhead execution:* hot/cold L1I partitioning, zero-ABI interprocedural register allocation (IPRA), `NOP`-patched speculative guards, lazy speculative compilation, and Futamura runtime specialization.
  - *Bandwidth-bound offload & incremental floor:* 512-bit SME2 / zero-copy unified-memory GPU offload where bandwidth-bound, plus transitive-`ValId` incremental execution so untouched subgraphs skip both recompilation and re-execution.
- **Author/lints vs. optimizer contract:** (1) Authors + types/lints own layout (`#[repr(soa)]`), effects (`#[blaze::pure]`, `using`), allocation, and algorithms; (2) functional composition (`.iter().map/filter/fold`, `zip_exact`, `reduce`, `machine`, `#[repr(wire)]`) deterministically erases to zero cost; (3) the optimizer owns silicon lowering (regalloc, SIMD/SME2/GPU width, unrolling, scheduling).
- **Scaling proof:** Verify algorithmic scaling with `perfladder` (Theil-Sen $\hat{\alpha} \le 1.35$, Amdahl $s$) and causal before/after claims with interleaved `AB`/`BA` + Bayes factor $\text{BF}_{10}$ via `swarm -- ab`.
- **Partition-Invariance Law (Item-Granularity Speed Floor):** For any item DAG $G=(I,E)$ and any crate/file partition $\Pi$ (from $1$ mega-crate/mega-file to $|I|$ micro-crates/micro-files):
  - **Cold span invariance:** $T_p(G,\Pi) = O(W(I)/p + T_\infty(G_{\text{item}}))$ — zero crate-level or file-level serial loops or barriers ($\max_\Pi T_p / \min_\Pi T_p \approx 1$).
  - **Incremental & store invariance:** $T_{\text{inc}}(\Delta,\Pi) = O(|\text{Cone}_G(\Delta)|)$ — independent of enclosing crate size $|C|$, file size $|F|$, and total store size $|S_{\text{store}}|$.

### 1.3 Subtraction-First & Prevent-by-Construction
Break public APIs freely across `bstd`, compiler crates, runtime and tools. Port every caller in one change. Delete duplicate paths, compatibility shims and deprecated wrappers so each invariant has one implementation.

- **Allocator provenance.** The canonical `bstd::cap::Vec<T>` stores zero bytes of allocator state. Use `blaze_own::cap::BrandedVec<'id, T>` when the type must tie growth and teardown to the same allocator.
- **Checked boundaries.** [bstd Safety Packs 1–4](docs/plan/design/using-alloc-unification.md#safety-packs-14) let callers validate once. Carry `Align`, finite floats and `RelSpan` inward. Bound recursion with `Depth<MAX>` and reservations with `WireSlice::checked_reserve_count`.
- **Shared primitives.** Lower capabilities through `using`, preserve causes with `ErrA | ErrB`, match finite enums exhaustively and model linear obligations in `machine`. Extend the compiler only for a general primitive that `bstd` lacks.
- **Prevention.** Prefer a type or invariant, then a deny lint or simulation oracle. If a failure recurs, reconsider the mechanism before adding another instruction.

### 1.4 Own & Dogfood the Whole Stack

- Use `blaze` for builds, checks, tests and smokes. Default to lazy JIT with persisted `CodeRecord`s and PGO. Expose one typed core through the REPL, RPC and thin terminal views.
- [`edition = "blaze-2026.11"`](docs/plan/design/edition.md#safe-by-default) and later default to safe code. `BlazeEdition::denies_macros()` bans `macro_rules!` and procedural macros. [Expansion](docs/plan/design/proc-macros.md) enforces this when the caller supplies its Blaze edition. Use `#[blaze::reflect]` and `inline for` for traversal and [`comptime fn(...) -> Type`](docs/plan/design/comptime.md) for synthesis.
- Pack 3 ships `blaze::no_macros_in_blaze_edition`, `blaze::lossy_map_err`, `blaze::ignored_fallible_result` and `blaze::unused_non_unit_return`.
- ZIR lowers `x |> f(a)` to `f(x, a)` and `x |> f(a, _)` to `f(a, x)`. Both `x |> match { ... }` and `x.match { ... }` use `x` as the scrutinee.

### 1.5 Soft Checkpoints vs. Stall-Only Watchdogs
Hard shell `timeout 600` / `timeout 900` repeatedly killed healthy, actively progressing builds right before completion. Separate the two concerns strictly:
- **Soft wakeup checkpoints (`NotificationTimeoutSeconds`, `.orc` `at <t>`):** wake at calibrated intervals to inspect live spans, CPU%, and output without interrupting healthy work.
- **Stall-only watchdogs:** kill ONLY on confirmed zero-progress / $0\%$ CPU hang (capturing `sample <pid>` or `gdb` stack trace first and logging the hang as a bug). Reserve hard wall-clock `timeout --kill-after=10s <s> <cmd>` strictly for $<30\text{s}$ deterministic probes.

---

## 2. Architecture & Tradeoff Hierarchy

See [docs/plan/design/bottom.md](docs/plan/design/bottom.md). Strict optimization priority:
$$\text{incremental + lints} > \text{remote / P2P} > \text{memory} > \text{cold} > \text{non-blocking GC} > \text{disk}$$

- **Outputs are records:** Item-grained, content-addressed records written once and read in place — the OS page cache is the only cache. No per-crate caching, allocation, or invalidation.
- **Stateless commands + expiry helper:** Commands answer and exit; an optional helper holds only what records rebuild. Forward wake (no persistent dep graph).
- **Scope:** `reth`, `tempo`, `blaze`; `check`/`build`/`run`/`test`; `#![no_std]` sans-IO `bstd` + `using alloc`. Out of scope now: `blaze watch`, Buck/Bazel compat, remote execution.

---

## 3. Communication Standard (Human-First, Teacher-Clear)

Optimize every reply for maximum human understanding, never for robotic formatting:

- **Short and high-level (3–6 lines by default):** lead with the answer, real bottleneck, or root cause; skip status walls, checklists, and internal plumbing unless asked.
- **Explain like a great teacher:** aim for genuine understanding, explain *why* something works or failed, and proactively surface and clear up misconceptions in plain, self-explanatory English.
- **No internal IDs or symbol soup:** never leak meaningless internal codes (`task-3308`, `U64`, `Gen #2.5`, commit hashes, run IDs, branch names) or cryptic math notation into normal replies. Separate facts from guesses in plain words (*"measured ~2 minutes"* vs *"rough guess: 1–2 hours"*), and use exact numbers or math only when asked or when they genuinely clarify a tradeoff.
- **Warm/cold timing markers:** use `🔅` for warm timings/runs and `🧊` for cold timings/runs (e.g. `🧊 4m 10s / 🔅 0.58 s`) — the sole emoji exception in otherwise emoji-free prose.
- **When something fails:** explain in plain English why it happened and what structural change (type, lint, invariant, or simulation test) prevents the entire class for good.

---

## 4. Before-Work Ritual & Skill Index

- **Start of work:** Sync `origin/main`. Root coordinator delegates strictly via `invoke_subagent`/`send_message` (`scripts --bin tasks`). Subagents orient with `must_read_blaze`, [agents/LIVE_REALITY.md](agents/LIVE_REALITY.md), and [docs/README.md](docs/README.md), query `agents/kb/` (`scripts --bin kb`), and log missing features or philosophy gaps in `agents/feature-requests.md` / `docs/philosophy.md`.
- **Interactive HTML artifacts:** Use `generative_ui` (`<agent-embed src="file:///..."></agent-embed>`, inline CSS with `var(--*)`, no CDN, `path`, or fixed `height`).

| Skill | Load before… |
|---|---|
| `must_read_blaze` | Any Rust/Blaze work in this repo (mandatory orientation) |
| `build-and-test` | Builds, checks, tests, `.orc` gates, timeouts, lane dispatch |
| `compiler-correctness` | Front end, MIR/LIR, optimizer, codegen, linker, caching, sandbox |
| `runtime-code` | `bstd`, `blaze-sys`, sans-IO cores, actors, concurrency, waits |
| `memory-and-data` | Allocation (`using alloc`), `Soa`, records, store, caches |
| `testing` | Unit/property/fuzz tests, `blaze-sim` DST, formal verification |
| `perf-and-tracing` | Profiling, tracing, `perfladder`, `swarm -- ab`, protocol/HW floor |
| `debugging` | `.blaze/profile.txt`, `blaze why`, `.orc` telemetry, causal claims |
| `changing-code` | Refactors, whole-ports, lints, `codex` big edits, architecture |
| `landing` | PRs, Rule-68 exact-tree smoke, admin-merge, releases (`releasing`) |
| `docs-and-scripts` | `docs/`, scripts, REPL/MCP/typed agent interfaces |
| `authoring-prompts` | Editing `AGENTS.md`, `AGENTS.explanation.md`, skills, or briefs |
