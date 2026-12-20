---
name: build-and-test
description: "Load before builds, checks, tests, CI, releases, deploys, benchmarks, bisects, measurements, commands that can hang, subagent fan-out, and lane startup or cleanup. Covers JIT-first Blaze, the SOTA bottom-up hill-climbing protocol (`blaze climb` + `--collect-errors=200`, modular file-disjoint `lower/` parallel 6–10 fast-Codex swarm, hard 5 s per-test JIT watchdog + differential `rustc` oracle), the Git-style CLI split, and `.orc` swarm receipts for runs over two minutes. See `testing` for writing tests and `landing` for merge smoke."
---

# Building, testing and measuring blaze

## blaze-builds-blaze (rule 2)

Use `blaze` for all builds, checks, tests, runs and smokes, including Rule-68 landing, the compiler
(`blaze-cli`, `blaze-launcher`, core crates), `scripts`, user projects, demos, examples, `bstd` and
Blaze-edition extensions (`edition = "blaze-2026.11"`). Never use `sccache`, `cargo`, or `rustc` in
builds or runtime shell-outs (`no-rustc`); reserve `rustc` strictly for differential output
cross-checks on newly green leaf crates. Reject unbuilt stubs loudly by default everywhere
(`no-fallback`). Never emit silent trap stubs or require `--deny-stubs`.

**Native Zig compiler (`compiler/`).** The Zig `0.17.1` `blaze` compiler in `compiler/` has zero C,
zero LLVM, and zero external linker. Keep `compiler/src/sema/lower/` split into file-disjoint
feature modules (`expr`, `call`, `methods`, `iter`, `traits`, `stdlib`), run `< 2 s` incremental
Debug `zig build` + `zig build test` during the inner loop, and reserve `-Doptimize=ReleaseFast`
(`~15 s`) for the final benchmark, test pass, and install. Store verified `blaze` builds in
`~/.blaze/store` tagged by `(version, git-commit, tree-digest)`.

**Git-style CLI.** Split the 253-crate `blaze-cli` monolith into a tiny `blaze` mux, a core compiler
binary (~65–75 crates, only `build`, `check`, `run`, `test`) and independent subcommand binaries.
Keep `blaze-repl`, `blaze-mcp`, `blaze-fmt`, `blaze-lint`, `blaze-fetch` (remote fetch/publish over
HTTP/TLS/QUIC), `blaze-tui` (VT/TUI), `blaze-ctx` and `blaze-bench` out of the core and mux.
Target 3–4× faster cold core builds alongside the native Zig compiler in `compiler/`.

**JIT first.** Use `blaze build -p blaze-cli` for self-builds and `blaze run -q -p scripts --bin ...`
for scripts. Default builds use lazy slot-based JIT with persisted `CodeRecord`s and PGO (`BPG1`).
Use `--bundle` with the PGO hot tier for self-contained portable binaries and canaries.
`--compile-all` eagerly compiles all reachable `CodeRecord`s in parallel without AOT linking.
Verify fixes in milliseconds or seconds with targeted `blaze test -p <crate>` unit tests and DSTs
(`sharpen-your-tools`), then run JIT end-to-end checks (`blaze-smoke 2`, `blaze build`/`run`/`test`
and real-project suites).

Reserve `--aot-experimental` for ~10s `blaze-fact-shim` backend/linker smokes, explicit milestone
static drops and broken-binary recovery. Never use `--aot-experimental` on `blaze-cli` for local
upgrades, development or daily canaries. Recover a broken Mac binary immediately with
the last known-good local `blaze` or `blaze-stage0` and `--aot-experimental`. Never wait for remote
CI or release to recover a broken or stale local binary (`sharpen-your-tools`).
Keep `pins/toolchain` strictly for fresh-machine sysroot/toolchain staging. If a working `blaze`
fails to build, check or test itself, log it in `agents/feature-requests.md` and fix `blaze` directly
(`no-fallback`).

For one-time bootstrap or release hops, take the fastest clean path (reuse an optimized local
release, cross-compile on a faster host or seed an empty cache). Never compromise architecture,
protocols, types, soundness or long-term design (`sota-first`). Guard every unavoidable one-release
stopgap in scripts, flags, pins or migrations with the exact broken version, pin or condition.
Force deletion as soon as it changes (`if pin != "<broken>" { fail("delete stopgap") }`).

See [docs/contributing.md](../../../docs/contributing.md).

## verify-on-real-projects (rule 7)

A verdict on blaze comes from real projects built by blaze: blaze itself, then large open-source
workspaces (ripgrep, nushell, bevy, wasmtime, tokio, ...). Climb workspaces bottom-up from leaf
crates (`depth 0` in `Cargo.lock` topological order) to the root binary using
`blaze climb <workspace> --json` (or `--collect-errors=200` with poison recovery), run each with
`blaze run` and `blaze test` under a hard `5 s` per-test JIT timeout, and cross-check newly green
leaf crates against `rustc` output as a differential oracle. Never build workspaces with `cargo` or
use `rustc` as a runtime fallback.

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
with its own target directory and outputs outside `/tmp`. Monitor disk use. Run measurements
supporting claims alone and report the load. Alternate base and new runs in the same window for
the edit-loop table.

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
2. **Stall-only watchdogs for builds; hard `5 s` per-test JIT watchdog for tests:** Terminate a
   long-running build ONLY when a stall watchdog or live probe confirms zero forward progress (no
   new spans/output AND `0%` CPU, or a `sample <pid>` / `gdb` trace proving a deadlock/infinite
   spin), never on elapsed wall clock while cores are actively advancing stages. By contrast, ALWAYS
   enforce a hard `5 s` per-test timeout in `blaze test` and `blaze climb` so an infinite-looping
   JIT test never hangs a worker. Reserve shell `timeout --kill-after=10s <s> <cmd>` strictly for
   short deterministic probes (`<30s`, e.g. `git`, `rg`, status checks) or calibrated CI ceilings.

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

**SOTA bottom-up multi-error hill-climbing protocol (mandatory default):**
1. **Bottom-up DAG hill climbing (`blaze climb` + `--collect-errors=200`), NEVER top-down 1-error serial loops:**
   Start from leaf crates (`depth 0` in `Cargo.lock` topological order) up to the root binary. Run
   `blaze climb <workspace> --json` (or `--collect-errors=200` with poison recovery) to get ALL
   deduplicated blocker clusters across the workspace in ONE `< 2 s` pass, ranked by Bellman EV
   (`crates_unlocked`, `hits`).
2. **Modular file-disjoint parallel fast-Codex swarm + `< 2 s` Debug inner loop:** Keep
   `compiler/src/sema/lower/` split into file-disjoint feature modules (`expr`, `call`, `methods`,
   `iter`, `traits`, `stdlib`) so `6–10` fast-mode Codex workers attack the top `6–10` blocker
   clusters in parallel — each with an extracted 10-line standalone repro and `< 2 s` incremental
   Debug `zig build` / `zig build test` inner loop. Reserve `-Doptimize=ReleaseFast` (`~15 s`)
   strictly for the final benchmark, test pass, and install.
3. **Hard `5 s` per-test JIT watchdog + differential `rustc` oracle:** Enforce a `5 s` per-test
   timeout in `blaze test` / `blaze climb` so infinite-looping JIT tests never hang a worker, and
   cross-check newly green leaf crates against `rustc` output.

**Mandatory `.orc` Mathematical Execution Gate (`blaze run -q -p scripts --bin swarm` +
`tools/orc/{priors,kpis,machines}.tab`):** Minimize long-horizon expected completion time — NEVER
invent prose timeouts or duration estimates. Before ANY `> 2 min` build, test, bench, CI, deploy,
or skip/deferral, run `blaze run -q -p scripts --bin swarm` (`validate`, `start --bg --no-ui`,
`updates`, `status`, `abort`, `calibrate`, `kpi record`/`report`, `ab`) over
`tools/orc/{priors,kpis,machines}.tab` (layered under `~/.blaze/orc/{history,kpis}.tab`) and cite
the `.orc` receipt:
1. **Bellman Fix Amortization (`J(a) = E[T_now] + γ·N_siblings·E[T_recur]`):** Model non-trivial
   fixes (`five_whys`, `sibling_sites: measured(N, from: "blaze query ...")`, `t_recur`, `gamma: 0.9`)
   so math favors root-cause/type/PL/lint fixes over point patches.
2. **Outer-loop gate, `forbid(bin, mode)` (`P = 0`), Bayesian `at <t>` checkpoints & fast-loop-first:**
   Gate `> 2 min` commands on `from_history("<job_key>")` and `E[T] = T / P(pass)`. Memoize dead
   `(bin, mode)` traps immediately (`P = 0`). Fix broken fast inner loops directly instead of
   routing around them via 10× slower outer loops. Attach `probe every ...` + `stop_when:` + `at <t>`
   survival checkpoints to verify progress or pivot early.
3. **Geometric Bug Posterior (`E[bugs_left] >= 2`) & `< 30s` Inner Oracles:** After any `> 5m`
   outer-loop failure, assume `E[bugs_left] >= 2` (never "last bug"). Collect blockers in one pass
   (`blaze climb --json` / `--collect-errors=200`) and run/expand `< 30s` inner oracles
   (`canary_ladder`, `smith`, `perfladder`, extracted 10-line repros) before re-entering the slow loop.
4. **Parallel Side-Checks, `🚨` >50% Speedup Alerts & Calibration:** Run capped-core falsifiers or
   disjoint tasks `a` in parallel whenever `E[T_done | a] < E[T_done | wait]` (`p * T_saved > (1 - p)
   * C_contention`); skip/defer ONLY with an `.orc` conflict or contention witness. Flag **>50%
   speedup** opportunities (`tools/orc/machines.tab`) with **`🚨`**. Record runs with `scripts --bin
   swarm -- kpi record` (`tools/orc/kpis.tab`) and calibrate with `scripts --bin swarm -- calibrate`.
5. **No-reset recovery & fail-fast by cost order (`µs/ms -> ms -> s -> min`):** Recover in place
   (fix the failing seam, drop only the failing branch, repair local binary via `blaze-builds-blaze`).
   Order checks by ascending cost (**µs/ms graph/hash/schema/pin/flag -> ms syntax/sigs ->
   `< 2 s` incremental Debug `zig build test` / `blaze test` / formal checkers -> s targeted
   unit/DST -> min full build/release/real-project**). Never hide a cheap check behind an expensive
   stage or pay for a slow loop when a smaller loop proves the seam.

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

1. **Deterministic sweep first:** run `blaze codemod`, `astlog`, or `ast-grep` for syntax-driven token, rename, and AST rewrites (`edit-rust-by-syntax`).
2. **Parallel fast-Codex swarm (`-c service_tier=fast` mandatory):** rank blockers bottom-up via `blaze climb <workspace> --json` (or `--collect-errors=200`) and fan out `6–10` fast-mode Codex workers (`bunx @openai/codex@latest exec --yolo -m gpt-6.3-astra -c model_reasoning_effort=low -c service_tier=fast` — NEVER without `-c service_tier=fast`; `--yolo` subagents allowed; escalate to `medium`/`high` only if stuck) across file-disjoint modules (`compiler/src/sema/lower/{expr,call,methods,iter,traits,stdlib}`), each with an extracted 10-line standalone repro (isolated worktree; `< 50` orchestrator steps; code/read-only analysis ONLY — zero builds/tests/git/PR/CI inside Codex).
3. **Sub-second deterministic checks + `5 s` JIT watchdog:** verify with `< 2 s` incremental Debug `zig build test` / `blaze test` (hard `5 s` per-test JIT timeout; differential `rustc` oracle on newly green leaf crates) instead of pre-test LLM diff reviews; reserve `-Doptimize=ReleaseFast` for the end.
4. **Built-in `inherit` workers own verification & landing:** inspect diffs, run checks/tests and Rule-68 smoke, open/merge PRs, and clean up worktrees.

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

## Full-send curriculum loop

Once HC13 is green, follow [docs/full-send-speed-playbook.md](../../../docs/full-send-speed-playbook.md). Advance only when the cheaper stage passes.
Run `perfladder --suite fn-curriculum`, then `perfladder --suite crate-curriculum` and `tasks converge` (245 crates, leaf-first).
Verify `bootstrap_fixpoint` and exact-tree Mac smoke before `corpus --top 500` (`check -> build -> test`).
Target 🔅 `<100 ms` for one edit and 🧊 `10–60 s` for a cold self-build. Block merges on `PASS -> FAIL`, `>15%` latency growth or `>25%` peak RSS growth.

## How a lane runs

From [docs/contributing.md#working-in-parallel](../../../docs/contributing.md#working-in-parallel):

- Prefer all lanes writing in one directory (how-to `agents/howto/H12.json`), with no worktree per
  lane (at most one temporary parallel worktree when the primary checkout is locked by an active
  integration/smoke/merge pass, removed immediately on merge), in new files or one area's files,
  with the edit tools or `ast-grep` only; a lane writes and commits and runs nothing else, and the
  main agent builds once and admits; never `git stash`.
- A lane's brief names the home (its `tools/homes.txt` row) of every shared helper the lane will
  need, and the `tools/switches.txt` row its piece opens or closes (`one-concept-one-home`).
- Builds, tests, smokes and benchmarks run on the Mac (rule 34); in CI, cross-compile all targets in parallel on ONE fast runner (`ix-cpu-32` via `--target` + `Sysroot::Pinned`) and reserve OS-specific runners strictly for native kernel execution checks.
- The verifier runs `blaze check` and targeted `blaze test -p <crate>` on every piece in seconds
  and returns errors to the lane at once.
  On each green head, run targeted unit tests and DSTs first, then `blaze check` and `blaze test`
  on real projects and extension crates. Cover all rule 2 targets and end-to-end smokes.
- Before landing, run JIT-first `blaze build -p blaze-cli -p blaze-launcher` (rule 2).
- Before a merge: the hello-world smoke of a release blaze built from the exact merge commit
  (`proof-before-merge`, the `landing` skill).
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
