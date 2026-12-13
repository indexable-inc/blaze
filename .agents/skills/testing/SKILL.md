---
name: testing
description: "How blaze tests and formally verifies its own code, the one home for it: few tests, each for hard-to-verify logic behind a stable interface; before running builds or tests on a change, run a fast code-only `bunx @openai/codex@latest --yolo -m gpt-6.3-astra -c model_reasoning_effort=low` pre-test diff review to catch obvious bugs, missing edge cases, or compile errors before burning test/build time; **No Unit-Tested Islands & failing-e2e-first** across every domain (compiler passes, runtime subsystems, transports, CLI, UI) — every new production pass/driver/handler must have a live non-test caller (`blaze::test_only`), never silently discard decision/session values (`#[blaze::linear]`/`#[must_use]`), never ship hardcoded stub callbacks (e.g. always-`NotFound` probes), and prove every shipped feature red->green end-to-end through its real production entry point rather than isolated helper unit tests; property tests, differential fuzzing, and deterministic simulation tests (DST) on blaze's own engine, `blaze-sim` (a case is a function of one tape of choices, shrunk and replayed; hostile-scale tiny caps via `SimLimits`/`Tape::tiny_cap`/`Tape::tiny_cap_or_shipped` + typed reach points so every seed crosses rollovers/splits/evictions/compactions; and durable-storage fault injection via `StorageFaultSwarm`/`StorageFault`/`StorageFaultPoint` for missing old segments/indexes, torn tails, stale manifests, reordered syncs, and mid-GC crash recovery), which replaces Hegel; `blaze_core::sim::Sim` (virtual clock, shuffled completions, failure injection, crashes that tear unsynced writes) for blaze-core's effects and `blaze-check` for interleaved atomics; an invariant oracle with planted-bug controls and tape replay; sans-IO cores as the precondition; round-trip tests for persisted state; testing a causal claim by removing the cause; and Blaze's 3-tier formal verification strategy (99% Blaze type-system proofs, ~1% `requires`/`ensures` + `crates/blaze-verify` feeding `Op::Assume`, ~0.01% Lean 4 ONLY for zero-TCB checkers like `BinaryVerifier` and Lean->Rust generated tables — never hand-mirroring compiler passes). What a persisted type is and where memory lives are the `memory-and-data` skill. Proof for concurrent, durable, crash-recovering, billing and data-deletion code is a DST, never a code review. Load before writing or changing a test, Lean proof, or `requires`/`ensures` contract, before starting any cross-layer feature, before changing anything concurrent, persisted, crash-recovering, billing or data-deleting (the store, the certificate, the profile history, a lock-free structure, a ring), and before claiming such code is correct."
---

# Testing blaze

## Fast standalone checks while a package is being checked

If `blaze test path.rs` reports a passing test but exits 125 with `is not a directory`
from `run_package.rs`, give the same test a directory target. Use a fresh directory
under this worktree's `.blaze/`, keep the normal shared store, and put the test and
the exact production functions it exercises in `src/lib.rs`. The minimal manifest
and command below work for dependency-free checks.

```sh
printf '[workspace]\n[package]\nname = "probe"\nversion = "0.1.0"\nedition = "2024"\n' > "$probe/Cargo.toml"
blaze test "$probe" --lib --workers 2 --all -- "$test_name"
```

Report this separately from the package test. It verifies only the included code.

## test-the-cause (rule 23)

A causal claim (this change caused the regression, this lock causes the convoy, this index makes it
fast) is tested by removing the cause and watching the effect go, not by checking that its premises
hold. Every cache, memo, or fast-path change MUST include a test asserting the fast path actually
HIT (`hits > 0`, `rebuilt <= N`, `workers > 1`) across every command that uses it — never just
output equality, which silently passes when a fast path has a 0% hit rate. Pin a load-bearing one
with a test named for the property. Run the control before the claim is written anywhere, the pull
request included: the same steps on the same machine state with the binary from before the fix. When
the old binary no longer shows the effect, the reproduction is gone; say so, and rest the claim on
the tests of the mechanism alone.

## persisted-state-round-trips (rule 26)

Anything blaze persists (the store's records, the certificate, the profile history; what a persisted
value is, is `outputs-are-records`) has a test that restores it and checks the result equals a fresh
build byte for byte, and a budget for a fresh process to first answer. A file that another version
of blaze can find (in the state directory, in a home, in `/tmp`) also has a test that a file of its
previous layout is handled: an old home after an upgrade is detected, reported by name and rebuilt,
and nothing is migrated (scope decision D36); a file outside a home is refused by name with what to
do, or left alone under a name that carries its layout. A restore that silently starts empty is a
failure blaze reports, naming why. A format that is written while blaze runs and read after a crash
also gets a DST (`dst-not-review`) that crashes it at every point and checks the restore.

## dst-not-review (rule 43)

Code that is concurrent (atomics, locks, lock-free rings, two threads or processes sharing state),
durable (anything written to disk that must survive), crash-recovering, billing or data-deleting is
proven by a deterministic simulation test (DST): one test on blaze's own engine (`blaze_sim::check`
/ `blaze_sim::simulate`) that draws an operation sequence, hostile tiny limits, the fault classes to
turn on, crash points and schedules from one tape, runs the code as a sans-IO core in the simulation
(`blaze_core::sim::Sim` for blaze-core's effects; `blaze-check` where two threads' atomics must
interleave), and checks an oracle that states the invariant ("every row recorded appears exactly
once after any crash"), with planted-bug controls (`plants!`, `controls`) the oracle must catch and
a failing tape that replays. **Hostile-scale / tiny-cap mandate:** Every DST for bounded storage,
segments, WALs, rings, caches, or batchers MUST parameterize its caps and limits down to tiny
boundary-crossing values (e.g. `64 B–4 KiB` byte caps or `1–4` slots via `blaze_sim::{SimLimits,
Limits}` and `Tape::tiny_cap` / `Tape::tiny_cap_or_shipped`) paired with typed reach points
(`points!`, `Config::must_reach_points`) so EVERY run triggers rollovers, multi-segment splits,
evictions, and compactions — never test a production cap such as 4 GiB only with 4 GiB.
**Missing-artifact & torn-state fault injection mandate:** Every durable store DST MUST inject
missing/evicted old files, segments, or indexes, torn unsynced tail writes, stale manifest roots,
reordered syncs, and mid-GC/compaction crash + restart recovery cycles
(`blaze_sim::storage::{StorageFaultSwarm, StorageFault, StorageFaultPoint}` and/or
`blaze_core::sim::Sim::{delete, rot, crash, every_cut}`), with planted-bug controls proving the
oracle catches every missing safeguard. A code review is not evidence that such code is right: it
finds candidates, and each one it finds becomes a case the DST must catch before the fix lands. A
Lean proof or a model check is evidence on top of the DST, never in place of it. A change to such
code without a DST that covers it is unfinished, whoever reviewed or proved it. The same simulation
is the default for any behaviour over time (an edit after a build, a restart, a crash, two requests
at once, a file replaced under a watcher, a cache hit after a key change, a retry, a timeout): write
the test against the sans-IO core driven by `blaze_core::sim::Sim` (virtual clock, a simulated
filesystem and network that can be slow, fail, tear or reorder, crashes at any step), not against a
spawned blaze process, real files, real sleeps or real threads. Such a test is declarative (the
steps and what must hold after each), runs under many seeds, and prints the seed and the step on
failure so it replays exactly. For incremental behaviour the shape is the revision test: a small
project and a sequence of source revisions with state kept between them, asserting after each what
was redone, what was reused, and that the result equals a clean build of that revision byte for
byte. Reach for a real process only for what a kernel alone can show (the order file events really
arrive in, executing a built program, signals, code signing, a real socket), keep those tests few,
and say in each which fact needed the real thing. Code that cannot run under the simulation (it
starts threads, opens sockets, reads the clock, spawns a process or touches the filesystem directly)
breaks `sans-io-cores`: cut the seam as part of the change, or record exactly what blocks it and
where, and never paper over it with a slower, flakier end-to-end test. A bug found by hand or in
production gets a simulated reproduction before its fix, minimized to the smallest revision sequence
or transcript that shows it. Prefer a property over examples, a reference model over assertions
about internals, and comparison with a clean build over expected output typed by hand.

## invariants-are-stated (rule 53)

What code must always do is written once, in blaze, and every check reads the same text. A contract
(`requires`, `ensures`) says what one call does. A reference model is a small, pure, sequential
implementation of what a component means, an ordinary type in the crate under `/// The reference
model:`. `/// The invariant:` goes on the test whose oracle checks an invariant, and `/// The
refinement:` on the test that runs an implementation against its model (or another implementation)
and compares. Each needs a control in the same file, a test named `the_oracle_catches_<the planted
bug>`. The statement then climbs a ladder without being rewritten: tested (a property test),
simulated (the deterministic simulation with faults and crashes), model-checked (every interleaving
to a bound), proved (Lean, from the same contract and model; say it as `/// The invariant (proved:
<proof file>):`). Durable, concurrent and crash-recovering code is at least simulated, and a proof
above that adds to the simulation, never replaces it (`dst-not-review`); prove the sans-IO cores and
what must never be wrong; a disagreement between two levels is a bug in one of them.
`scripts/src/bin/invariants.rs` (`blaze run -q -p scripts --bin invariants -- '<json>'`) collects
every statement with its level into `docs/plan/invariants.md` (`write`) and fails the gate (`check`)
when one has no control, names a missing proof, or the list is stale. Before changing or
regenerating code, read the invariants its crate states: they are what the new code is judged
against. A promise in a doc comment is either derived (an effect attribute the build checks) or a `#
Guarantees` / `# Invariants` item ending in ``Evidence: [`test`]``, ``Evidence: Lean `Name` `` or
`Unverified: why`; never prose alone. The `claims` lints refuse a doc the effect walk refutes, a
promise held by nothing and a stale pointer; the ledger refuses a crate's count of open claims
growing or any claim's level dropping (docs/plan/design/claims.md).

See [docs/plan.md#11-proof-by-check-not-by-review](../../../docs/plan.md#11-proof-by-check-not-by-review).

## verified-compiler (rule 57)

Blaze uses a strict 3-tier formal verification strategy — never hand-mirroring large Rust compiler
passes in Lean (model drift!). (1) **Tier 1 (99% of code):** zero-cost type-system proofs in Blaze
Rust (`Soa`, `region`, `using`, Views, `&out`, `Pod`, `GhostCell`, `#[blaze::immovable]`, `Neon`,
`Gpu`) — zero manual proofs required. (2) **Tier 2 (~1% tricky invariants):** in-language
`requires`/`ensures` contracts checked by `crates/blaze-verify` (inductive prover feeding LIR
`Op::Assume` for zero-cost bounds/disjointness elision). (3) **Tier 3 (~0.01% security/compiler
crown jewels — Lean 4):** use Lean 4 ONLY for tiny zero-TCB checkers
(`lean/BlazeAarch64/BinaryVerifier.lean` guarding `MAP_JIT`) and single-source Lean -> Rust
generated tables (encoder bitmasks, rewrite axioms), backed by `blaze-sim` differential fuzzing
across the full Rust compiler. Nothing counts as proved until Lean has checked it in the gate with
only its allowed axioms and no `sorry`; `docs/plan/invariants.md` gives each claim its level, and
`docs/plan/design/formal-verification.md` tracks the shrinking TCB.

See [docs/plan/design/formal-verification.md](../../../docs/plan/design/formal-verification.md).

## simulate-first (rule 64)

Merged into rule 43, `dst-not-review` (`testing` skill).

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

This skill is the one home for how blaze tests and formally verifies its own code. Other skills and
docs point here: `build-and-test` says how tests are run (`blaze test`, the central loop, the main
agent runs it), `debugging` says how a cause is found from the profile, and `runtime-code` holds
`sans-io-cores`, which is this skill's precondition.

## 3-Tier Formal Verification Strategy

| Tier | Share | Mechanism | Scope & Rule |
|---|---|---|---|
| **Tier 1** | ~99% | Blaze Rust type-system proofs (`Soa`, `region`, `using`, Views, `&out`, `Pod`, `GhostCell`, `#[blaze::immovable]`, `Neon`, `Gpu`) | Default for all code; zero manual proofs required. |
| **Tier 2** | ~1% | In-language `requires`/`ensures` + `crates/blaze-verify` | Inductive prover for tricky invariants, feeding LIR `Op::Assume`. |
| **Tier 3** | ~0.01% | Lean 4 + `blaze-sim` differential fuzzing | **Never hand-mirror large Rust compiler passes in Lean (model drift!).** Use Lean 4 ONLY for tiny zero-TCB checkers (`lean/BlazeAarch64/BinaryVerifier.lean` guarding `MAP_JIT`) and single-source Lean -> Rust generated tables (encoder bitmasks, rewrite axioms), backed by `blaze-sim` differential fuzzing across the full Rust compiler. |

## Which test, and how many

Write few tests, each where it pays:

- **Hard-to-verify logic behind a stable interface** (billing math, durability ordering, data
  deletion, a key's coverage, a codec): a unit or property test beside the code. If the
  signature is still moving, don't write one yet; prove it end to end and come back.
- **Concurrent, durable, crash-recovering, billing or data-deleting code**: a deterministic
  simulation test (DST), below. This is the requirement of `dst-not-review`, not an option. A
  Lean proof is extra evidence on top of the DST and never replaces it.
- **A bug found in a real crate**: that crate's own tests under `blaze test`
  (`verify-on-real-projects`); an edit-loop bug: a step in the edit harness
  ([docs/harness.md](../../../docs/harness.md#adding-a-test)).
- **A slow or flaky reproduction**: shrink it (blaze-sim's shrinker, treereduce, `git bisect`) into a
  test that runs in seconds, named for the property it breaks. That one is always allowed.
- **Parsers of hostile bytes**: fuzzing (`crates/blaze-fuzz`).

Keep suites small and focused on stable contracts (no bloat or brittle tests of internal shape), while starting every cross-layer feature or fix with one failing end-to-end acceptance test (`failing-e2e-first`) that proves the real path is wired end-to-end. Always apply **fail-fast by cost order** and iterate in the **tightest loop first** (`sharpen-your-tools`, `codex-for-big-refactors`): run cheaper falsifiers first (µs/ms graph/hash/schema -> ms syntax/sigs -> fast `gpt-6.3-astra -c model_reasoning_effort=low` pre-test diff review to catch obvious bugs, missing edge cases, or compile errors before burning build/test time -> s unit/DST/check -> min full build/release), never hide a cheap check behind an expensive stage, prove the exact seam with a `#![no_std]` fixture, single-crate test, or filtered unit/DST/E2E check in ms–s, and only escalate to full `std`, full-workspace, or standalone AOT runs *after* the tight loop is green.

## Property tests and simulations: `blaze-sim`

blaze owns its test engine (decision D37,
[docs/plan/design/sim.md](../../../docs/plan/design/sim.md)): `crates/blaze-sim`. A case is
a function of one tape of labelled, bounded choices in which 0 is the calm choice; the engine
draws tapes from fixed seeds, shrinks a failing tape to the fewest and smallest choices that
still fail, and prints one line that replays it.

- `blaze-sim.workspace = true` under `[dev-dependencies]`. A test is a plain `#[test]` that
  calls `blaze_sim::check(Config::cases(200), |tape| { .. })`; the body draws from `tape` and
  panics, or returns `Result<(), Broke>`.
- Every draw has a label, which a failure prints: `tape.below(n, "kill")`,
  `tape.int_in(1..=60, "size")`, `tape.coin("the sync fails")`, `tape.pick(&KINDS, "kind")`,
  `tape.vec(0..=40, "ops", op)`. A generator of a domain value is a function of the tape
  (`fn op(tape: &Tape) -> Op`). Make the calm choice the quiet one: no fault, the first
  alternative, the list ends.
- Seeds are fixed (256 from 0 unless the test says), so a green run is green again. From
  outside: `BLAZE_SIM_SEEDS=<n>` runs more, `BLAZE_SIM_SEED=<n>` one seed, and
  `BLAZE_SIM_TAPE='<tape>'` the tape a failure printed.
- A check fails by name when its cases drew nothing, were all discarded, or never reached a
  point it lists (`Config::must_reach`, `tape.reached(..)`). Mark the state a bug needs with a
  reach point, so a green run shows the run got there.
- Hegel is gone from the tree (ledger row V12): every property test and simulation is a
  `blaze_sim::check`. Never proptest, quickcheck, arbitrary or bolero.

## Deterministic simulation tests (DST)

A DST runs real blaze code (not a model of it) against a simulated machine whose every choice is
drawn: when a completion arrives, which effect fails, where the power goes out, which thread
runs next. The engine searches those choices, shrinks a failure to the smallest run that still
fails, and replays it exactly.

### Hostile-scale tiny caps & storage fault injection (`blaze-sim`)

Never test a production cap (like a 4 GiB segment or 4096-slot cache) only at production scale,
and never write a durable-store DST that omits missing artifacts, torn tails, stale roots, or
mid-GC crashes:

- **Hostile tiny limits (`blaze_sim::{SimLimits, Limits}`, `Tape::tiny_cap`, `Tape::tiny_cap_or_shipped`):**
  Every bounded store, segment log, WAL, ring, cache, or batcher takes its caps as a value struct
  (never a hardcoded `const`) and draws tiny boundary-crossing values (`64 B..=4 KiB` bytes,
  `1..=4` slots) via `SimLimits::draw_hostile(tape)` / `tape.tiny_cap(min, max, label)` /
  `tape.tiny_cap_or_shipped(shipped, min, hostile_max, label)` so every seed triggers rollovers,
  multi-segment splits, evictions, and compactions while still exercising `SHIPPED` on a slice of
  seeds. Pair every cap with a typed reach point (`points!`, `Config::must_reach_points`) so a
  run that never crossed the boundary fails by name (`Verdict::Unreached`).
- **Missing-artifact & torn-state fault injection (`blaze_sim::storage`):**
  Every durable-store DST draws a swarm via `StorageFaultSwarm::draw(tape)` and injects faults
  through `swarm.draw_fault(tape, state)` + `fault.apply(&mut target, tape)` (implementing
  `StorageFaultTarget`) covering all five durable-storage fault classes:
  `MissingArtifact` (externally unlinked/evicted old segment or index), `TornTail` (byte- or
  512 B sector-truncated unsynced tail), `StaleManifestRoot` (lagging/reverted manifest root),
  `ReorderedSync` (later sync durable ahead of an earlier unsynced write), and `CrashMidGc`
  (power loss mid-GC/compaction + crash-recovery reopen). Require `<StorageFaultPoint as Point>::IDS`
  in `Config::must_reach_points` and add planted-bug controls (`plants!`, `controls`) proving the
  oracle catches each missing safeguard. Worked example: `crates/blaze-sim/src/tests/storage.rs`.

### What exists today: `blaze_core::sim::Sim`

`crates/blaze-core/src/sim.rs` is a seeded, single-threaded `Driver` for blaze-core's effects
(files, syncs, renames, watches, lists, processes, sockets):

- `Sim::new(seed, Faults { .. })`: a virtual clock (`advance`), completions delayed up to
  `max_latency` and delivered in a shuffled order, an effect failed once in `fail_one_in` (a
  failed append writes a random part of its bytes, a failed sync makes nothing durable), clones
  refused (`no_clone`, as on ext4), watch changes lost (`lose_change_one_in`).
- `crash()`: power loss. Everything in flight is gone; each file keeps what was synced plus a
  random prefix of the later changes, the last of which may be torn. A whole-file write or rename
  that completed is kept whole.
- Targeted faults: `fail_syncs`, `hold_syncs`/`release_held` (a commit that hangs), `slow_writes`,
  `hold_lists`/`fail_lists`, `hold_sends`, `lose_changes`, `fill` (a full disk: appends and
  writes under a directory past its room fail with ENOSPC, an append keeping the part that fit),
  and `record` to see the order completions were told in.
- A lock table for `Effect::Lock`/`Effect::Unlock` (flock's semantics, never waiting: a lock that
  another excludes is `Done::Contended`), with `hold_lock`/`release_lock` for another process's
  lock of a file; a crash lets every lock go, another process's too.
- `program` for spawned processes (a memory limit kills, as a cgroup does), `dial`/`peer_*` for a
  peer outside the simulation.
- Reads into and writes from memory the asker owns (`Effect::ReadInto`, `Effect::WriteFrom`),
  carried out against the registered memory itself (`blaze_core::Memory` for a test's own): a
  read scribbles its span with `sim::SCRIBBLE` at submit and fills it at completion, so a
  reader of a span in flight sees the scribble; a write takes its bytes from memory at
  completion, so memory changed in flight is what lands; a failed write, and one in flight at a
  crash, lands any of its 512-byte sectors, and a crash tears unsynced writes from memory by
  sector. Targeted: `hold_reads`/`release_reads`, `fail_reads`, `short_reads`, and `rot` (a
  block changed on disk under what was synced). `crates/blaze-core/src/sim/pages.rs` is the
  worked example: a pool-shaped page store, its oracle, five planted bugs and seed replay.

Examples: `crates/blaze-cas/src/plain/tests.rs` (the plain store under `Sim`: two writers, power
cuts at any completion, failed effects, a reader after); `crates/blaze-graph/src/sched/tests.rs`
for the scheduler core.

Its limits: its own choices (latency, delivery order, what a crash tears) hang off one seed the
test draws, so a failure's plan is shrunk and its schedule is not, until `Sim` takes the tape;
it is one thread, so it interleaves a core's steps and the IO completions between them, not two
threads' atomics (that is `blaze-check`, next); it has one process and one version of the code;
and its file system is simpler than a kernel's (a completed whole-file write or rename is
durable).

### Interleaved atomics: `blaze-check`

`crates/blaze-check` is blaze's model checker for lock-free code
([docs/plan/design/model-checker.md](../../../docs/plan/design/model-checker.md)): under
`--cfg blaze_check` a crate's `sync.rs` hands out the checker's atomics, locks and threads, every
atomic operation is a switch point, and `blaze_check::model(..)` runs the schedules (every one
to a bound, or a sample) on one OS thread; `CHECK_REPLAY` reruns a failing one. Two atomics that
must move together, a ring, a table: a model test there, with its planted bug. It has no disk
and no crash: a structure that is both lock-free and durable is also stepped one atomic at a
time as an actor under `Sim`, until the two share a tape.

### Where it is going: one tape

[docs/plan/design/sim.md](../../../docs/plan/design/sim.md), in its order: `Sim`'s generator becomes the tape, so its latencies, delivery order, tears and
failures are shrunk with the plan; `blaze-check`'s sampled schedules draw from the tape, so one
case interleaves threads and crashes a disk; `Sim`'s disk takes the three-layer crash model (a
write durable only through a sync, a directory entry only through its directory's), with
several processes and two versions of the code on one disk. Until a piece lands, model what it
lacks in the test (draw which actor steps next; run the old and new codec against one simulated
disk).

### The recipe

1. **Make the code a sans-IO core** on blaze-core's effects (`sans-io-cores`): it reads time from
   the injected clock, hands back effects, and takes completions. A core that opens files,
   spawns threads or sleeps cannot be put in the simulation; making it a core is the first part
   of the change, not optional cleanup.
2. **Write one check** (`blaze_sim::check`) that draws everything from the tape:
   - the operation sequence (`tape.vec(1..=40, "ops", op)`: record, flush, merge, read, retire,
     restart, ...);
   - the fault classes to turn on, as a swarm: each run draws a subset (sync failures, short
     writes, latency, ENOSPC, lost watch changes) so a rare class is not drowned by a common one;
   - the crash points (after which op, or after how many completions);
   - the schedule: which actor (thread, process or a reader) takes its next step;
   - the `Sim` seed (`tape.next_u64("sim seed")`), until `Sim` takes the tape itself.
3. **Run it in the simulation**: drive the core with the `Sim` driver, crash it, reopen it (the
   restart runs recovery exactly as a real start would), and keep going.
4. **Check an oracle that states the invariant**, against a plain model kept beside the run, at
   every step and after every crash: "every row recorded and flushed appears exactly once after
   any crash", "a reader never sees a file the manifest does not list", "no byte is deleted while
   a pin holds it", "the bill equals the sum of the usage recorded, once". Assert what is
   true, not what the code happens to do.
5. **Planted-bug controls**: for each safeguard (the sync before the rename, the order of commit
   and consume, the second atomic), a test plants its removal (a test-only switch in the core)
   and expects the DST to find a counterexample within its case budget. An oracle that misses a
   plant is too weak; fix the oracle or the draws before trusting a green run. This is
   `test-the-cause` applied to the test itself.
6. **Replay a failure**: the report prints the least tape, its choices that are not calm by
   label, and the line that replays it (`BLAZE_SIM_TAPE='..'`). Pin it as a plain `#[test]`
   named for the property it broke, which gives that tape. It replays exactly because nothing
   in the run reads real time, real threads or hash order (`deterministic-output`); a case that
   does is reported as not a function of its tape.

A DST is fast enough for the merge gate at its default case count, and runs long with
`BLAZE_SIM_SEEDS`.

### Worked example: the profile's history (deleted 2026-11-27)

The profile crate (deleted on 2026-11-27 with the rest of the profile, end-state.md D178) kept a
history on disk: `manifest.json`, rewritten to a hidden name and renamed over the last under
`manifest.lock`, was the one commit point of a flush, a merge and a retire; and the flight
recorder's postmortem rings were mmapped, so a crashed daemon's last events survived. The code is
gone; the lesson stands. On 2026-11-04 a code review of this code, which
had landed with tests, found eight bug classes. None of its tests could have caught them, and
each maps to a DST capability that does:

| Bug class the review found | What catches it |
|---|---|
| No fsync of the new manifest (and its directory) before the rename: after a crash the name points at a torn or empty file | Crash points plus a rename that is durable before the data it names (the three-layer disk of sim.md; today's `Sim` keeps a completed whole-file write whole, so write it through appends and syncs to see it there) |
| A crash between the commit and its consumption (files listed, ring cursor not yet advanced) double-counts rows on restart | A crash point at every effect and the exactly-once oracle (today's `Sim::crash`) |
| A flush that fails part way (one table written, the next not) leaves a manifest naming half a flush | Swarm fault classes: `fail_one_in`, `fail_syncs`, short writes, ENOSPC (`fill`) |
| A DEBUG hold (data kept for a reader) is lost on a crash, and the data is deleted under it | Crash and restart with the oracle "nothing a live hold names is deleted" |
| Recovery runs on the writer's open but not on a read: a reader after a crash sees what a crash left | Draw a reader as its own actor after each crash, with the oracle on what it reads; several processes on one disk (sim.md) |
| Version skew on retired names: an older daemon reads the newer naming of retired files as live, or deletes them | Version skew, two builds' cores on one directory (today, both codecs in one test on one `Sim`) |
| A lost `flushed` update when a ring moves between two atomics: a writer's store lands between the mover's load and its store | A switch point at every atomic operation (`blaze-check`), plus what a crash keeps of a mapped ring (not modelled yet) |
| Recovery holds `manifest.lock` while it walks the directory, so a daemon that starts during it blocks | Multi-process restart on the virtual clock with a bounded-progress oracle: the second daemon's first answer arrives within its bound (`hold_lists`/`slow_writes` today; a second process once the disk holds several) |

From 2026-11-04 the writer was a sans-IO core (`history/files.rs`, marked
`#![blaze::sans_io]`; `manifest.rs`, `retire.rs`, `compact.rs` and `merge.rs` too) driven by
`history/drive.rs`, and its DST was `history/files/tests.rs`: it drew flushes, build ends
(merges), crashes at a completion count and reopens (recovery), with swarm faults
(`fail_one_in`, `fill` for ENOSPC, `fail_syncs`, a held `manifest.lock`), and its oracle was that
after any crash and reopen the rows in listed files plus the rows recovered equal the rows
recorded, each once, no listed file is missing or torn, and the history always opens. Its
planted bugs (`files::Plant`) were the first two rows of the table: no sync before a rename, and
a flush's consumption marked after its commit.

The full DST for such a writer draws records, flushes, merges, retires, pins, reads and restarts, crashes at any
point, and checks: every row recorded and flushed appears exactly once; no file a live pin's
generation lists is deleted; a reader opened after any crash sees only listed files; a restart
reaches its first answer within its bound. Each row of the table is a planted bug it must catch.

## Waits under the sandbox's filter

Every wait that reaches the real kernel (a new system call, a new driver, a pool or loop that
parks on one) gets one test that runs it in a process of its own under the build-script sandbox's
seccomp filter, marked as the sandbox launcher marks one, with a bound: list the case and call
`blaze_core::wait::filtered::{take_over, run}` (`crates/blaze-core/src/wait/filtered.rs`; its own
tests cover every public wait of `blaze_core::wait`, blaze-graph's `pool.rs` the workers' park), and
match on `Ended`, where a wait that does not end is `Ended::Hung` naming the case, never a hung
test. Its control is the same case not marked, which has to fail naming `io_uring_setup`. Linux
only, so it runs in CI: macOS's sandbox filters no system call by number and has one wait driver.

## Persisted state and causes

- `persisted-state-round-trips` (above): a restore equals a fresh build byte for byte; a DST adds
  the crashes.
- `test-the-cause` (above): remove the cause, watch the effect go. The method for finding a cause
  in the first place, from the profile, is the `debugging` skill.
