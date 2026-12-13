---
name: build-and-test
description: "How blaze is built, checked, tested and measured, and how a lane runs: **Mandatory `.orc` mathematical gate (`blaze run -q -p scripts --bin swarm` + `tools/orc/{priors,kpis,machines}.tab`):** before ANY `>2m` build/test/bench/CI/deploy or skip/deferral, run `scripts --bin swarm` (`validate`, `start --bg --no-ui`, `updates`, `status`, `abort`, `calibrate`, `kpi record`/`report`, `ab`, `selftest`) and cite the `.orc` receipt — NEVER invent uncalibrated prose timeouts or magic numbers. Minimize long-horizon Bellman cost `J(a) = E[T_now] + γ·N_siblings·E[T_recur]` (root-cause/PL/lint fixes beat point patches); gate `>2m` runs on empirical `tools/orc/priors.tab` + `forbid(bin, mode)` memory (`P = 0`) + Bayesian survival checkpoints (`at <t>`); assume `E[bugs_left] >= 2` and run `<30s` inner oracles (`blaze test -p blaze-ladder --test canary_ladder`, `smith`, `perfladder`) before re-entering `>5m` outer loops; run capped parallel side work whenever `p·T_saved > (1-p)·C_contention` (no binary \"0 CPU\" taboo; skip ONLY on a concrete `(worker, file)`/dep witness or higher `E[T_done]`); flag any **>50% speedup** opportunity with **`🚨`**; log every real run via `scripts --bin swarm -- kpi record` (`tools/orc/kpis.tab`) and run `scripts --bin swarm -- calibrate` (Brier score). `blaze` itself builds, checks, tests, and smokes everything — including Blaze (`blaze-cli`, `blaze-launcher`, `scripts`), user projects, demos, `bstd`, and extension crates — with zero `cargo` or `rustc` in normal dev, testing, or landing (JIT-first: default `blaze build` is lazy JIT+PGO with zero stubs, `--bundle` + PGO hot tier builds portable binaries/canaries, `--compile-all` eagerly compiles reachable `CodeRecord`s with zero AOT linking, and `--aot-experimental` is reserved for fast `blaze-fact-shim` backend/linker smokes, explicit milestone static drops, and broken-binary local recovery via `blaze`/`blaze-stage0` — NEVER use `--aot-experimental` on `blaze-cli` for local upgrades/dev/canaries). Never silently bypass a broken shared `~/.blaze/store` with a scratch `/tmp` `BLAZE_HOME` (stop/escalate as P0; fresh-store unit/DST tests only). Fail-fast by cost order (µs/ms graph/hash/schema -> ms syntax/sigs -> fast `gpt-6.3-astra -c model_reasoning_effort=low` pre-test diff review -> s unit/check -> min build/release). All agent work on the Mac (no VM/AWS); single-runner cross-compile in CI (`--target` + `Sysroot::Pinned` on ONE `ix-cpu-32` runner; OS runners strictly for native kernel checks). Use soft wakeup checkpoints (`NotificationTimeoutSeconds` / `.orc` `at <t>`, never killing progressing builds) + stall-only watchdogs (kill only on confirmed zero-progress / 0% CPU hang; never hard wall-clock `timeout` on an actively progressing build). Root coordinator delegates purely to subagents (`codex` `gpt-6.3-astra -c model_reasoning_effort=low` for exploration, diagnosis, big edits in isolated worktrees, and pre-test diff review; zero git/PR/CI/deploy ops; `inherit`-model workers orchestrate, verify, build once, and land). How tests are written is `testing`; merge smoke is `landing`. Load before any build, check, test run, CI/release/deploy/benchmark slow loop, bisect or measurement, before any command that can hang, before splitting work across subagents, and when starting or ending a lane."
---

# Building, testing and measuring blaze

## blaze-builds-blaze (rule 2)

**100% pure `blaze` (zero `cargo`/`rustc`, JIT-first, zero stubs):** `blaze` itself builds, checks,
tests, runs, and smokes EVERYTHING — including the compiler (`blaze-cli`, `blaze-launcher`,
`scripts`, and core crates), user projects, demos, examples, and `bstd` / Blaze-edition (`edition =
"blaze-2026.11"`) extension crates — via `blaze check`, targeted `blaze test -p <crate>`, `blaze run
-q -p scripts --bin ...`, and `blaze build -p blaze-cli` (zero `cargo` or `rustc` in normal dev,
testing, scripts, or Rule-68 landing). Slot-based JIT + persisted `CodeRecord`s + persisted PGO
(`BPG1`) is THE primary execution, test, build, and dogfooding path. **JIT-first for `blaze` itself
(structural default):** Use `blaze build -p blaze-cli` (~60s cold, seconds incremental). NEVER use
`--aot-experimental` on `blaze-cli` for local Mac upgrades, dev iteration, or daily canaries: it
burns 20–56 min compiling ~18k mostly-cold functions. Default `blaze build` is lazy JIT + PGO. Use
`--bundle` + PGO hot tier for self-contained portable binaries/canaries. `--compile-all` eagerly
compiles all reachable `CodeRecord`s in parallel with zero AOT linking. Reserve `--aot-experimental`
strictly for fast ~10s `blaze-fact-shim` backend/linker smokes, explicit milestone static drops, and
broken-binary recovery. Unbuilt stubs are NEVER allowed and are always refused loudly by default
everywhere (zero silent trap stubs, no `--deny-stubs` opt-in flag; `no-fallback`). Never shell out
to `rustc` or `cargo` from inside `blaze` at runtime (`no-rustc`). **Fast discovery:** verify fixes
first with targeted `blaze test -p <crate>` unit tests and DSTs in milliseconds/seconds
(`sharpen-your-tools`), then verify end-to-end on the JIT path (`blaze-smoke 2`, `blaze
build`/`run`/`test`, and real-project suites). Promote verified binaries into the CAS shelf
(`~/.blaze/bins/<hash>/` via `bin_shelf`). Never sccache. **Broken-binary recovery & fresh-machine
staging (never wait hours on remote CI/release):** Stock `cargo +nightly` can no longer compile
Blaze (`#3250` migrated ~40+ crates to native `using alloc:` / `with alloc = ...` syntax), so local
broken-binary recovery on Mac runs the last known-good local `blaze` / `blaze-stage0` binary with
`--aot-experimental` (~5–8 min locally) rather than waiting hours on a slow remote CI/release build
— **waiting on slow remote CI/release to recover a broken or stale local `blaze` binary is an
anti-pattern** (`sharpen-your-tools`). Keep `pins/toolchain` strictly for fresh-machine
sysroot/toolchain staging, and keep 100% pure JIT-first `blaze` (zero `cargo`/`rustc`) for all
normal dev, checking, testing, scripts, and Rule-68 smokes. If a working `blaze` hits a bug
building, checking, or testing itself, log it in `agents/feature-requests.md` and fix `blaze`
directly rather than quietly falling back (`no-fallback`). **Bootstrap hops only (never
architecture):** In the narrow sliver of one-time bootstrapping / release-hop bottlenecks (jumping
past a slow unoptimized stage-0 compiler, publishing an already-built optimized local release
binary, cross-compiling a bootstrap artifact from a faster host, or seeding an empty initial cache),
take the fastest clean bootstrap shortcut — **never** take shortcuts in architecture, protocols,
types, soundness, or long-term design (`sota-first` still governs 100% of code). **Mechanical
tripwire on unavoidable stopgaps:** any unavoidable one-release bootstrap stopgap (across CI/release
scripts, compiler/toolchain flags, runtime/protocol pins, or migrations) MUST be mechanically
trip-wired to the exact broken version, pin, or condition (`if pin != "<broken>" { fail("delete
stopgap") }`) so advancing the pin forces immediate loud deletion — never leave an undated or
unbounded workaround that silently calcifies.

See [docs/contributing.md](../../../docs/contributing.md).

## verify-on-real-projects (rule 7)

A verdict on blaze comes from real projects built by blaze: blaze itself, then large open-source
workspaces (ripgrep, nushell, bevy, wasmtime, tokio, ...), each run with `blaze run` and its own
tests with `blaze test`. A project whose tests pass under blaze is correct for what they cover; a
failing test is a blaze bug to fix. Never build a project with rustc or cargo to diff against: no
reference build, no output comparison with rustc's, no harness that runs cargo for an oracle. A
test's expectation states what is right, not what rustc printed.

See [docs/harness.md](../../../docs/harness.md).

## own-nightly (rule 8)

blaze is its own toolchain: it builds every project with its pinned nightly (`pins/toolchain`,
bumped daily), ignoring rust-toolchain files, rustup, `RUSTUP_TOOLCHAIN` and `RUSTC`. Projects pin
the blaze version, not Rust's.

See [docs/toolchain.md](../../../docs/toolchain.md).

## measure-the-exact-tree (rule 22)

A measurement, bisect or checkpoint names the exact tree it ran on (a content digest of the sources
and the blaze binary's hash) and keeps that tree; never re-sync or rebuild between measuring and
committing. A result you can't tie to a tree is not evidence.

## work-on-the-mac (rule 34)

Agent work runs on the Mac: builds, checks, one crate's tests or the whole test run, the smoke
before a merge (`proof-before-merge`), benchmarks and real-project runs. There is no VM for agent
work and no AWS host: no VM per lane, no shared build VM, no dev host (`fleet-ops`, `dev-aws-N`).
**Single-runner cross-compile invariant (CI):** never spin up slow OS-specific runners (`macos-*`,
`windows-*`, multi-job per-OS compile matrices) to build, check, lint, or package targets when our
own cross-compiler + linker (`--target` + `Sysroot::Pinned`) can cross-compile every target (Linux,
macOS, Windows across `aarch64`/`x86_64`) in parallel on ONE fast runner (`ix-cpu-32`). Reserve
OS-specific CI runners strictly for execution checks that only that target kernel can actually
observe (real Linux/Win32/Darwin kernel behavior, syscalls, signing) — never for compilation or
artifact builds; where CI cannot observe it either, stop and say what is missing. Whenever you
observe a slow OS build runner or multi-job compile matrix doing work `--target` + `Sysroot::Pinned`
can do on `ix-cpu-32`, collapse it onto the single fast runner and delete the slow runner jobs in
the same wave (`whole-ports`, `sota-first`). On the Mac a dedicated verifier/builder subagent runs
the builds on behalf of the root coordinator (write-only coding lanes run none:
`fan-out-write-only`, `agents-are-a-cost`): at most three heavy builds at once in all, niced, each
with its own target directory, outputs kept outside `/tmp`, the disk watched (a 312 GB target filled
it on 2026-11-13; the machine restarted under load on 2026-11-15). A measurement a claim rests on
runs alone, since three runs at once made every number of a night unusable; it names the load it was
taken under, and the edit-loop table compares base and new alternately in one window.

See [docs/contributing.md#working-in-parallel](../../../docs/contributing.md#working-in-parallel).

## fan-out-write-only (rule 35)

A lane is strictly write-only. It edits only the disjoint paths its brief gives it, in the one
directory (`one-directory-for-lanes`), with the edit tools or `ast-grep` only
(`edit-rust-by-syntax`), and does nothing else: it runs no build, check, test, or profile, no cargo,
rustc, miri, blaze or built binary, starts no helper process, and does not poll or wait on anything.
It says plainly that its code has not been compiled, lists the tests it wrote and any cross-lane
touchpoints, and stops. A shared signature changes with all its callers in one pass (`whole-ports`).
The root coordinator orchestrates verification purely via subagents (`agents-are-a-cost`): fan out
all disjoint write-only lanes in parallel to write the full ideal end-state in one sweep
(`sota-first`), assign any remaining cross-lane glue to a coding lane, and then spawn a dedicated
verifier/builder subagent to build, check, test, and smoke the entire tree all at once at the end.
Route any compile or test errors back to the owning lane by file name; never waste cycles building
or profiling intermediate piecemeal waves while the end-state is still being written. Waiting on
per-lane or per-wave builds is the waste this rule removes: every separate build has to be redone on
the combined tree anyway. A clean combined tree joins main only after the full test suite, merge
gate, and Rule-68 release smoke (`proof-before-merge`) pass on that exact commit.

## one-directory-for-lanes (rule 36)

Prefer all lanes working in one directory: the integration checkout on the Mac, on the integration
branch. There is no worktree per lane; the one narrow exception is a single temporary parallel
worktree when the primary checkout is locked by an active integration, smoke, or merge pass, which
must be removed immediately on merge (`clean-up-lane`). Every lane edits there, within the paths its
brief gives it, and commits its own piece; a dedicated verifier/builder subagent builds and tests
once on behalf of the root coordinator and admits each piece (`fan-out-write-only`,
`agents-are-a-cost`). A lane's paths are new files, or the files of one area (one crate, one module)
that no other lane touches; a brief that would have two lanes edit one area's old code in place is
split differently, or the rewrite gets a fresh core beside the old code (`agents-are-a-cost`). A
lane says when its piece is ready to be built and what test shows it; until then its half-written
files must not break the build for the others (add new code beside the old and switch over last, or
keep it behind a module that is not yet referenced). Two lanes never write the same file: the
brief's paths say who owns what, and a lane that needs a line in another's file asks the
coordinator; two pieces that must rewrite one file are one lane's, or run one after the other. Never
`git stash`: it takes every lane's uncommitted changes in the directory, and its one stack is shared
by the whole repository.

## clean-up-lane (rule 39)

When a lane is done, delete what it made: its scratch homes and directories, any blaze process left
running for it (a build's helper, by pid), and its merged branch.

## ledger-decides (rule 46)

Decisions are rows in `docs/plan/decisions.json`. A task is a named piece of one decision, or of one
design doc's unbuilt part, with its outcome and the check that decides it written as a command.
Before reading, planning, or branching, always fetch and sync to the latest `origin/main` (never
inspect or work off a stale checkout or old branch), and run the piece's check on main's exact tree.
A piece with no check gets one written first, as part of the work. Done means the check passes on a
named commit and has joined the gate or the release train, so it cannot regress silently; nobody
types "done" for code nobody ran. A piece that fails twice records what blocks it and stops.

See [docs/plan.md#how-the-work-is-run](../../../docs/plan.md#how-the-work-is-run).

## every-agent-has-a-task (rule 47)

Start an agent only with a task: a decision row's id, or a named piece of a decision or design, with
its outcome and its check in one line each, the paths it may touch and what done prints. A sub-agent
takes its parent's task unless given its own. The agent app's sidebar lists tasks with their agents
under them, so name the task for a person reading that list: what is being done, not who does it.

See [docs/plan/design/tasks.md](../../../docs/plan/design/tasks.md).

## agents-are-a-cost (rule 48)

**Root coordinator pure delegation:** When you are the root (coordinator) agent talking directly to
the user, make **NO** direct file-read, file-edit, search, or shell tool calls — ONLY spawn or
message subagents (`invoke_subagent` / `send_message`). Delegate ALL reading, research, planning,
editing, building, checking, testing, and PR landing to subagents so the root coordinator's context
stays tiny and it remains immediately responsive to incoming user requests at all times. Keep
delegation purposeful (an agent costs its whole context, so write crisp interface-first briefs with
owned paths, contracts, and checks, and never start an idle fleet just to summarise). **Parallel /
Capped-Core Side-Check & Conflict-Witness Rule (`.orc` `scripts --bin swarm`, No Binary "0 CPU"
Taboo or Phantom Deferral):** Optimize expected wall-clock time to verified completion `E[T_done]`
using `blaze run -q -p scripts --bin swarm` + `tools/orc/{priors,machines}.tab`. Never treat an
active checkout or running build as a single serial lock, never skip a capped-core falsifier or
disjoint task on a binary "0 CPU" taboo, and **never defer work until "after wave/PR N merges" for
vague conflict risk**. Run any capped-core falsifier or disjoint task `a` in parallel with a slow
build whenever `E[T_done | a] < E[T_done | wait]` (i.e. `p * T_saved > (1 - p) * C_contention`,
declared via `.orc` `parallel_when:`), and flag any **>50% speedup** opportunity across
machines/cores with **`🚨`**. You may skip or defer `a` ONLY if you cite an `.orc` receipt witnessing
either (1) a concrete `(worker, file)` collision or data/runtime dependency, OR (2) `E[T_done | a]
>= E[T_done | wait]`. Otherwise branch an isolated temporary worktree (removed immediately on merge)
and dispatch the worker in that **same turn** rather than queuing behind the active worker. There is
no cap on lanes beyond disjoint files and `E[T_done | a] < E[T_done | wait]`; if you are about to
say a ready piece is "queued", "next", or "when a lane frees up", start it immediately instead.
**DAG Task Queue (`agents/tasks.json` + pure-Blaze `blaze run -q -p scripts --bin tasks` / live
Git-attested task coordinator):** Record EVERY user request and multi-step work item in the acyclic
task DAG (`deps` and `touches` path prefixes) via `blaze run -q -p scripts --bin tasks --
'{"command": "add", ...}'` (or the live Git-attested task coordinator once deployed) and admin-merge
queue updates immediately. Pop maximally parallel, mutually file-disjoint ready tasks (`{"command":
"ready"}` / `{"command": "pop", ...}`, automatically respecting active `in_progress` file locks),
stage each lane's clean commit (`{"command": "stage", ...}`) after fast crate-local unit tests with
zero redundant cold full-workspace builds, and mark merged items complete (`{"command": "done",
...}`) to Kahn-forward-wake the next parallel wave. **No option-picking or deferred-execution
stalls:** Never pause to present a menu of options, ask which fix to pursue, or serialize
independent work whenever multiple actionable gaps surface across disjoint areas — across (1) user
criticism or design-review feedback, (2) benchmark, profile, or dogfooding gaps, and (3) follow-up
fixes, PR/CI findings, or sibling-class sweeps. Briefly note any tradeoff, immediately launch ALL
best long-term SOTA fixes in parallel subagents across disjoint paths/branches, verify once, and
admin-merge unprompted (stopping only for truly irreversible or security/billing-boundary
decisions). **Always use one unified merge train:** Parallel lanes work on disjoint branches and
keep clean per-lane commits. Fold every ready disjoint branch into the same train on `origin/main`.
Never run separate verification, rebase, or PR trains for parallel lanes. One integrator uses one
warm store to build the combined tree once and run one check, test, and exact-tree Rule-68
`blaze-smoke 2` pass for the ready batch. If a branch fails, drop only that branch, verify the
remaining exact tree on the same train, and land the rest together in one batch PR. Refresh
installed binaries, mark the merged tasks done, and clean up their branches and worktrees. Coupled
coding lanes are write-only. **Pause-and-resume lane coordination (`HOLD` on contention or
clean-store witness):** When a P0 blocker or local `blaze` binary upgrade requires a clean store or
causes heavy competing builds to satisfy `E[T_done | a] >= E[T_done | wait]`, message those
competing lanes to `HOLD` (never apply a blanket binary "0 CPU" taboo to capped-core falsifiers or
disjoint edits that satisfy `E[T_done | a] < E[T_done | wait]` and do not touch the contended
store). Keep held worktrees intact and wake them in small batches once unblocked. A lane that finds
itself appending to a list every other lane appends to has found a duplicated fact: say so, and the
list becomes one declaration. Do not give one lane a numbered list of pieces that do not depend on
each other, and do not stage intermediate piecemeal waves when the full ideal end-state can be
written in one parallel sweep.

See [docs/plan.md#how-the-work-is-run](../../../docs/plan.md#how-the-work-is-run).

## every-command-has-a-timeout (rule 69)

**Strictly separate soft wakeup checkpoints from stall-only watchdogs — NEVER hard wall-clock
`timeout` an actively progressing build:** Hard shell `timeout 600` / `timeout 900` kills healthy,
actively progressing builds right before completion and wastes the entire run. Every command an
agent runs, and every step of a script or job, MUST use the right bound from `tools/orc/priors.tab`
via `blaze run -q -p scripts --bin swarm` (NEVER uncalibrated prose guesses or unbounded waits):

1. **Soft wakeup checkpoints (`NotificationTimeoutSeconds` / `.orc` `at <t>` ladder) — NEVER kills a
   progressing process:** For builds, releases, long test suites, and any `>30s` command, run in the
   background with `NotificationTimeoutSeconds` and `.orc` `prior:` + `probe every ...` + `at <t>`
   checkpoints so you wake at calibrated intervals to inspect live spans, CPU%, and output while
   healthy work keeps running uninterrupted.
2. **Stall-only watchdogs — kill ONLY on confirmed zero-progress / `0%` CPU hang:** Terminate a
   long-running build ONLY when a stall watchdog or live probe confirms zero forward progress (no
   new spans/output AND `0%` CPU, or a `sample <pid>` / `gdb` trace proving a deadlock/infinite
   spin), never on elapsed wall clock while cores are actively advancing stages. Reserve hard
   wall-clock `timeout --kill-after=10s <s> <cmd>` strictly for short deterministic probes (`<30s`,
   e.g. `git`, `rg`, status checks) or per-step CI ceilings calibrated well above the 99th-percentile
   prior.

On any confirmed stall before the kill, take a stack sample (`sample <pid>` on macOS, `gdb -p <pid>
-batch -ex 'thread apply all bt'` on Linux) and record the profile path the watchdog names
(`bounded-progress`); the report quotes that line. A hang in blaze is a bug to report with that line
and file (an `agents/kb/` entry via `scripts/src/bin/kb.rs` at least), and the fix is in blaze.
Never wait a hang out, never rerun with a longer limit hoping it passes (`no-fallback`), and never
let a script sleep and poll with no bound. A wait of more than a minute runs in the background with
a notification when it ends; the root coordinator delegates builds and long jobs to subagents
(`agents-are-a-cost`) and never sits in a foreground wait while the user or lanes need it.
**Mandatory `.orc` gate, `at <t>` Bayesian checkpoints, & skeptical pre-mortem on every `>2 min`
loop (CI, releases, full builds, deploys, long benchmarks):** Before launching any `>2 min` command,
run `blaze run -q -p scripts --bin swarm` (`validate`/`start --bg --no-ui`/`calibrate`) backed by
`tools/orc/{priors,kpis,machines}.tab`, refuse memoized forbidden traps $(b,m)\in\mathcal{F}$
($P(\text{pass})=0$), fix a broken fast inner loop instead of routing around it via a 10x slower
outer loop, and attach explicit soft `at <t>` Bayesian survival checkpoints (`sharpen-your-tools`)
to verify live progress or pivot early. Never sit passively assuming it will go green — run any
capped-core falsifier (`canary_ladder`, `smith`, `perfladder`) or disjoint side task $s$ on $k_s$
cores in parallel iff $\hat{p}_s\Delta\hat{T}_{\text{saved}} > (1-\hat{p}_s)\hat{C}_{\text{cont}}(k_s)$
(`agents-are-a-cost`) and actively audit every seam end-to-end both **before launching** AND **while
waiting**: (1) **unwired callers & live entry points**; (2) **wire, auth, flag, env, and version
parity**; (3) **stale pins & inputs**; and (4) **cache & timeout cliffs**. Killing a P0 seam
mismatch in seconds beats waiting out a doomed 30-minute run (`claims-from-evidence`,
`sharpen-your-tools`).

## act-on-snapshots (rule 80)

Nothing acts on a half-made change. An edit is often one of several that belong together (a
transaction, as an agent makes them), and the states between are invalid, so work starts only when
asked for, on a snapshot of the tree taken at that moment, and its result names that snapshot
(`measure-the-exact-tree`). Nothing builds, checks, lints, commits or publishes on save or in the
middle of a multi-file edit: blaze has no `watch` (`no-state-between-requests`), no hook runs a
build on write, a lane's half-written files are not compiled until it says its piece is ready
(`fan-out-write-only`), and no script publishes a result for a tree that changed under it. How: a
command reads the tree once, at its start, and refuses by name a file that changed while it ran,
never mixing two states.

## real-run-first (rule 82)

A new command, path or mode (a check on the new item layer, a new backend, a new store) is run end
to end on a real project, hello-world first, on the day its first piece compiles and before more is
built on it: by a dedicated verifier/builder subagent, with a release blaze of the exact tree
(`measure-the-exact-tree`), and again after every round of lanes. It writes the profile from that
first run (`slow-is-p0-traced`), and the run is read through it: what `blaze explain` cannot say
about the run's time or memory is the run's first bug, fixed before the next piece. What that run
prints is the state of the work: its first failure is the next task, and its timing line says where
the time goes before anyone optimises. Unit tests on fixtures and a passing simulation say the
pieces agree with their models, not that the command works: nothing is reported as working, and no
second piece is designed on top, until the real run has been made and its output read. A lane's
brief names the real run that judges its piece. Where the real run cannot be made yet because a
piece is not written, say which piece, and make the nearest real run that can be made (the real std
keyed by the new key rule, the real project gathered) instead of a fixture. When finding each
failure of the real run would cost one release build, first write the test that finds every such
case in one run (key every crate of std, check every item), then fix what it lists.

## sharpen-your-tools (rule 88)

For a Stage-0 regression, start with
`make -j2 -C tools/mblaze test-stage0-case CASE=31_emit_c99_slices`.
One fixture must exit zero with identical stdout at `-O0` and `-O1`. Run
`stage1-front-smoke` and `gate-d` afterward to verify Stage 1 and the CLI build.

For a Stage-1 Gate D type error, first run
`make -j2 -C tools/mblaze stage1-check-item ITEM=core::prefetch_read` with the failing
`crate::function` or 32-digit hex item key from the same CLI context. Batch related
selectors in one comma-separated `ITEM` (`--check-item`). This resolves one graph,
type-checks bodies in order and stops at the first error. For standard library and
fixture functions, use the smaller workspace.

```sh
make -j2 -C tools/mblaze stage1-check-item ITEM='core::prefetch_read,helper::two,helper::check_projected_field' ITEM_CONTEXT=front-smoke
```

This skips dedicated borrow checking, specialization and linking. Verify executable
output with the full gates afterward.
Keep `STAGE1_OPT=0` for quick compiler rebuilds. For repeated probes on a fixed compiler,
pass `STAGE1_OPT=1` each time. Reuse `OUT` to share the generated C. Make appends `-O1` to
the `STAGE1_BIN` base path and keeps the debug compiler available.
`stage1-check-item` and `gate-d` print the timestamped log path under `STAGE1_SMOKE_DIR`.
Subtract successive `elapsed_s` values to time phases or batches and check the final `exit`.
See [Stage-1 probes](../../../tools/mblaze/README.md#reproduce-a-stage-1-type-error).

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
invariants -> ms syntax/signatures/wire framing -> fast `gpt-6.3-astra -c model_reasoning_effort=low`
pre-test diff review -> s targeted unit/DST/check -> min full build/release/real-project run**) so
cheap invariants fail at millisecond 0. **Never hide a cheap check behind an expensive stage** and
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

## alarm-on-any-compile-failure (rule 90)

Whenever any target repository, workspace, or crate fails to compile, exits non-zero, or leaves even
a single item unchecked (including partial checks, missing Tier-1 SFI / Tier-2 Sentry macro/script
or `CrateScope` records, failing build scripts or proc macros, or incomplete typeck/borrowck), flag
it prominently at the top of your reply in clear plain English (no siren emojis or ALL CAPS). Never
bury partial compilation failures in footnotes, never treat a subset passing as the whole repo
working, and never report benchmark timings from an incomplete check without explicitly naming the
repo, exit status, unchecked item count, and root cause upfront.

## no-python-dogfood-blaze (rule 101)

**Write EVERYTHING in Blaze (`#![no_std]` Rust + `bstd`), NEVER Python (`tools/python-allowed.txt`
is frozen legacy — zero new `.py` files):** Every repo script (`scripts/src/bin/*.rs`), task queue,
test/bench harness, code/asset generator, and CI helper MUST be written in pure Blaze (`#![no_std]`,
`bstd::cli`, strict typed JSON/TAB input per `scripts-take-typed-input`), NEVER Python or any ad-hoc
external scripting language. `tools/python-allowed.txt` is a strictly shrinking legacy list enforced
by `blaze run -q -p scripts --bin docs -- check`: NEVER add a path to `tools/python-allowed.txt` and
NEVER create a new `.py` file; delete legacy `.py` files as they are replaced in Blaze. **Dogfooding
reflex (treat temptation as a P0 Blaze bug):** if you ever feel tempted to reach for Python because
`blaze run` startup/cold-build feels slow, or because `bstd`/CLI/tooling lacks a library or
ergonomic feature, **STOP immediately** — DO NOT bypass Blaze with Python. Instead: (1) write the
tool in pure Blaze (`scripts/src/bin/*.rs` or `bstd`), (2) log the exact friction, latency, or
missing library primitive in `agents/feature-requests.md`, and (3) fix the root cause in Blaze or
graduate the missing primitive into `bstd` (`own-the-language`, `guard-the-cause`,
`sharpen-your-tools`). Every tool we dogfood in Blaze exposes real latency and ergonomics bugs that
make Blaze better for every user.

See [docs/plan/design/scripts.md](../../../docs/plan/design/scripts.md).

## failing-e2e-first (rule 102)

**No Unit-Tested Islands & Red-to-Green Vertical E2E Gate (all domains — compiler passes, runtime
subsystems, transports, CLI, UI):** Building isolated passes, drivers, handlers, or endpoints whose
crate-local unit tests pass while the live production seam stays unwired (or routing a demo through
a legacy macro/path to get green output) is a **false completion**. Enforce four structural
invariants across every domain — (1) language/compiler passes (`parser -> body-build/typeck -> lower
-> IR -> backend`), (2) runtime subsystems, transports, caching/incremental/remote-CAS/protocol
handlers, and (3) `bstd`/CLI/UI/GPU drivers and apps: (a) **Live non-test caller required
(`blaze::test_only`):** every new production pass, driver, or handler MUST have a live non-test
caller wired into its real production entry point — never leave production code reachable only from
`#[cfg(test)]` (enforce via `blaze::test_only`); (b) **Never silently discard decision/session
values (`#[blaze::linear]` / `#[must_use]`):** decision structs, session guards, handles, and plan
outputs returned by cores or builders must be linear/must-use and actually consumed by the caller —
never dropped unread or replaced with no-op placeholders; (c) **Zero hardcoded stub callbacks
(`no-fallback`):** never ship production wiring backed by stub closures or placeholder probes (such
as always-`NotFound` lookups, empty fetchers, or constant-`false` gates) that make tests compile
while bypassing real behavior; (d) **Trace live callers & write a failing E2E acceptance test
FIRST:** before writing implementation code or fanning out parallel lanes on any user-facing or
cross-layer feature/fix, grep/inspect from the real production entry point down to the backend to
verify every middle seam, write one minimal failing E2E acceptance test exercising the exact
capability through the real production entry point with zero legacy/macro shortcuts, and observe it
failing on the missing seam before implementing. Crate-local unit tests are inner-loop diagnostics,
not completion — a task is NEVER done (and you NEVER stop after a partial "Wave 1" PR) until the E2E
test passes end-to-end through the real new path and any replaced legacy path is deleted
(`whole-ports`).

## codex-for-big-refactors (rule 104)

**Default `codex` `gpt-6.3-astra` worker for exploration, diagnosis, big edits & pre-test diff review
(`blaze codemod` -> code-only `codex` `gpt-6.3-astra` -> fast pre-test diff review -> our `inherit`
workers):** Default to `bunx @openai/codex@latest --yolo -m gpt-6.3-astra -c
model_reasoning_effort=low` (code-only; `low` by default, escalating to `medium`/`high` only when stuck on a hard bug) for **heavy codebase
exploration, bug diagnosis, big/mechanical code edits** (paired with `blaze codemod` where
syntax-driven), and **fast pre-test/pre-build diff review**, while our own workers (using the
default `inherit` model) **orchestrate, verify, and land**: (1) **Deterministic sweep first (where
syntax-driven):** run `blaze codemod` (or `astlog` / `ast-grep`) for mechanical token-pattern,
path-rename, and AST rewrites (`edit-rust-by-syntax`). (2) **Code-only `codex` `gpt-6.3-astra` worker
for exploration, diagnosis & edits:** invoke `bunx @openai/codex@latest --yolo -m gpt-6.3-astra -c
model_reasoning_effort=low` by default for heavy codebase exploration, root-cause bug diagnosis,
simple well-scoped tasks, and big/mechanical multi-file edits (running edits inside a dedicated
isolated git worktree; bump to `-c model_reasoning_effort=medium` or `high` only if stuck on a hard
bug). **Strict boundary — code and read-only analysis ONLY:** external `codex` workers MUST NOT run
any git remote, release, or ops actions — zero `git push`, zero `git merge`, zero PR
creation/merging (`gh pr`), zero CI triggers, zero Cloudflare commands, and zero deploy/publish
actions. (3) **Fast pre-test / pre-build diff review before burning build/test time:** before
running builds or tests on a change, run a fast read-only `bunx @openai/codex@latest --yolo -m
gpt-6.3-astra -c model_reasoning_effort=low` review of the diff (`git diff`) to catch obvious bugs,
missing edge cases, unwired seams, or compile errors up front (`sharpen-your-tools`), and fix any
findings before spending build/test time. (4) **Our `inherit`-model workers own orchestration,
verification & landing:** our own subagents/workers (using the default `inherit` model) scope briefs
and orchestrate lanes, inspect the diagnosis or worktree diff, run `blaze check` / `blaze test` (and
exact-tree Rule-68 smoke), open and merge the PR, and clean up the worktree.

## no-scratch-store-bypass (rule 105)

**Never silently bypass a broken shared `~/.blaze/store` with a scratch `/tmp` `BLAZE_HOME`:** Do
NOT work around a failing, corrupt, incompatible, or wedged shared local `~/.blaze/store` by
pointing `BLAZE_HOME` (or `HOME`) at a scratch `/tmp/...` directory during builds, checks, tests,
scripts, or smokes. Routing around a broken shared store is a silent fallback (`no-fallback`,
`guard-the-cause`) with two severe costs: (1) it hides real `blaze-store` corruption, rollover,
lock, GC, or upgrade bugs instead of fixing them before users hit them, and (2) it destroys shared
warm-cache speed across lanes and builds by forcing repeated cold recompiles. **When the shared
local store fails, STOP immediately:** preserve the failing store state and exact error/repro,
escalate, and fix the store bug as **P0** (paired with a deterministic simulation test under
`dst-not-review` covering the failure class). **Narrow allowed exceptions:** isolated unit or DST
tests that explicitly exercise fresh/empty/corrupt stores, or a deliberate cold-build measurement
where an empty store is the explicit experiment (never a workaround for a broken shared store).

## How a lane runs

From [docs/contributing.md#working-in-parallel](../../../docs/contributing.md#working-in-parallel):

- Prefer all lanes writing in one directory (how-to `agents/howto/H12.json`), with no worktree per
  lane (at most one temporary parallel worktree when the primary checkout is locked by an active
  integration/smoke/merge pass, removed immediately on merge), in new files or one area's files,
  with the edit tools or `ast-grep` only; a lane writes and commits and runs nothing else, and the
  main agent builds once and admits; never `git stash`.
- **Pause-and-resume lane coordination.** When a P0 blocker or local `blaze` binary upgrade needs
  100% CPU or a clean store, message parallel lanes to `HOLD` at zero CPU. Keep their worktrees intact
  and wake them in small batches once unblocked.
- A lane's brief names the home (its `tools/homes.txt` row) of every shared helper the lane will
  need, and the `tools/switches.txt` row its piece opens or closes (`one-concept-one-home`).
- Builds, tests, smokes and benchmarks run on the Mac (rule 34); in CI, cross-compile all targets in parallel on ONE fast runner (`ix-cpu-32` via `--target` + `Sysroot::Pinned`) and reserve OS-specific runners strictly for native kernel execution checks.
- **Soft checkpoints vs. stall-only watchdogs (`every-command-has-a-timeout`):** For builds, tests,
  and `>30s` runs, use **soft wakeup checkpoints** (`NotificationTimeoutSeconds` / `.orc` `at <t>`,
  which NEVER kill an actively progressing process) paired with a **stall-only watchdog** that kills
  ONLY on confirmed zero-progress / `0%` CPU hang (taking `sample <pid>` before the kill and
  quoting it). NEVER wrap an actively progressing build in a hard wall-clock shell `timeout 600` /
  `timeout 900` (reserve hard `timeout --kill-after=10s <s> <cmd>` strictly for `<30s` deterministic
  probes).
- The verifier checks and tests every piece in seconds with `blaze` (`blaze check` and targeted
  `blaze test -p <crate>` — no `cargo`/`rustc`, rule 2), covering the compiler crates, `scripts`,
  user projects, demos, `bstd`, Blaze-edition crates, and end-to-end smokes. Errors go back to the
  lane at once.
- Rounds on the green head: verify unit tests & DSTs in seconds via targeted `blaze test -p <crate>`,
  then verify `blaze check` / `blaze test` on real projects and extension crates. Before landing, use
  JIT-first `blaze build -p blaze-cli -p blaze-launcher`. Use `--bundle` + PGO hot tier for portable
  binaries and canaries. Never use `--aot-experimental` on `blaze-cli` for local upgrades, dev
  iteration, or daily canaries. Reserve it for fast ~10s `blaze-fact-shim` backend/linker smokes and
  explicit milestone static drops.
- Before a merge: the hello-world smoke of a release blaze built from the exact merge commit
  (`proof-before-merge`, the `landing` skill).
- **Fail-fast by cost order & tightest loop first (`sharpen-your-tools`):** Order checks strictly
  by cost in every pipeline — compiler, CI/release, protocol, test, and agent loops
  (**µs/ms graph/hash/schema -> ms syntax/sigs -> s unit/check -> min build/release**) — so cheap
  invariants fail at millisecond 0; **never hide a cheap check behind an expensive stage**. Never
  pay for a full `std` compile, full-workspace check, or standalone AOT binary when a `#![no_std]`
  fixture, single-crate test, or filtered unit/E2E check proves the exact seam in ms–s. Escalate to
  the large loop only *after* cheaper falsifiers and the tight loop are green.
- Checking a change fast, per commit
  ([docs/contributing.md#checking-a-change-fast](../../../docs/contributing.md#checking-a-change-fast)):
  `blaze check`, then
  `blaze test $(blaze run -q -p scripts --bin changed -- '{"base": "<the commit before>", "print": "args"}')`.
  `changed` prints `-p <name>` for the packages the commit touched and their dependents, in the
  order to test (`--workspace` when everything moved: then `blaze test` alone);
  hand the first error back to the agent that wrote the code. Never let thousands of lines pile
  up unchecked behind an hour-long build.
- A lane script, a harness and your own loop check every command's exit status and stop at the
  first failure (`set -euo pipefail`; `check=True`), unless the line says why not. A command
  that does not exist (`blaze daemon stop`) fails and a script that goes on measures nothing true
  ([docs/contributing.md#scripts-that-run-commands](../../../docs/contributing.md#scripts-that-run-commands)).
- Run harnesses with `RUST_BACKTRACE=0`.
- Done (`clean-up-lane`): any blaze process the lane left running, any home it made, and its
  merged branch (`git branch -D <branch>`).

## 3-layer exploration, diagnosis, big-edit & pre-test review pyramid

For heavy codebase exploration, bug diagnosis, big/mechanical code edits, and pre-test diff review:

1. **Deterministic `blaze codemod` first (where syntax-driven):** handle mechanical token-pattern, path-rename, and AST rewrites with `blaze codemod` (or `astlog` / `ast-grep`).
2. **Code-only `codex` (`gpt-6.3-astra`) by default:** delegate heavy codebase exploration, bug diagnosis, big/mechanical multi-file edits (inside an isolated git worktree; escalate to `medium`/`high` only when stuck on a hard bug), and a **fast pre-test/pre-build diff review** (`git diff`) before running builds or tests to catch obvious bugs, missing edge cases, unwired seams, or compile errors up front, via `bunx @openai/codex@latest --yolo -m gpt-6.3-astra -c model_reasoning_effort=low`. **Strict boundary — code and read-only analysis ONLY:** external `codex` workers must NEVER run `git push`, `git merge`, `gh pr`, CI, Cloudflare, or deploy/release actions.
3. **Our `inherit`-model workers own orchestration, verification & landing:** our own workers (using the default `inherit` model) orchestrate lanes, review the diagnosis or worktree diff, run `blaze check` / `blaze test` (and exact-tree Rule-68 smoke), open/merge the PR, and clean up the worktree.
