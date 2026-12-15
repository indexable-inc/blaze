---
name: debugging
description: "How to find out why a blaze run did what it did from what it records: `.blaze/profile.txt` (each phase's tasks planned and entered, wasted entries, why tasks were entered), `.blaze/start.txt`, `--stats`, `--status-every` and the signal status, `blaze why <file[::item]>` and `blaze explain <status>`, plus **`.orc` causal telemetry & inner oracles**: `blaze run -q -p scripts --bin swarm -- kpi report` (BOCPD changepoint detection & Pearl back-door stratification over `tools/orc/kpis.tab`), `scripts --bin swarm -- calibrate` (Brier score & bias factor over `tools/orc/priors.tab` + `forbid(bin, mode)`), `scripts --bin swarm -- ab` (interleaved `AB`/`BA` + `BF10`), and `<30s` inner falsifiers (`canary_ladder`, `smith`, `perfladder`) assuming `E[bugs_left] >= 2` before re-entering slow outer loops. Also the method: reproduce, capture, claim a cause, remove it and watch the effect go, never silently bypassing a broken shared `~/.blaze/store` with a scratch `/tmp` `BLAZE_HOME` (stop/escalate and fix store bugs immediately as P0), defaulting to code-only `bunx @openai/codex@latest --yolo -m gpt-6.3-astra -c model_reasoning_effort=low` for heavy codebase exploration and bug diagnosis (escalating to `medium`/`high` only when stuck on a hard bug; zero git/PR/CI/deploy ops; our `inherit`-model workers orchestrate, verify, and land), **Prevent-by-Construction on Failure** (on any build, test, CI, or runtime failure, explain in plain prose why it failed and what cleaner code, type/invariant, PL/`bstd` feature, or lint prevents the entire failure class by construction, and implement it — never point-patch), and separating verified facts from guesses in plain English. Adding spans and making a speed claim are `perf-and-tracing`; how memory is meant to be held is `memory-and-data`. Load before debugging a slow, rerunning, memory-hungry or non-converging build, before reading the profile, and before making a claim about why a build did something."
---

# Debugging blaze from its profile

## Identify the compiler behind a staged JIT executable

Read the embedded v2 launcher manifest without executing the file. Set `exe` to its path.

```sh
rg -aUo '(?-u:BZSTUB_SLOT_0001PATCHED_STUB_001(?s:.{4})mode=jit-exec\nversion=2\nblaze_hex=[0-9a-f]+\ncheckout_hex=[0-9a-f]+)' "$exe" |
  perl -ne 'print "$1=",pack("H*",$2),"\n" if /^(blaze|checkout)_hex=([0-9a-f]+)$/'
```

The launcher re-execs the printed compiler for JIT work (blaze-launcher/src/unix.rs).
Resolve its symlinks and check the installed generation's meta.json before attributing a
compiler failure to the checkout. No match means this probe found no v2 JIT header.

## ask-the-profile-first (rule 17)

Every check already records each phase's tasks planned and entered, its wasted entries and why tasks
were entered, in `.blaze/profile.txt` in the checkout; `blaze run` writes its start to
`.blaze/start.txt`, and `--stats` prints one line at exit (a path that records nothing is
unfinished: `slow-is-p0-traced`). A why question (slow, rerunning, memory-hungry, idle workers,
hung) starts with those lines, `blaze why <file[::item]>`, `blaze explain <status>`, `blaze run -q
-p scripts --bin swarm -- kpi report` (BOCPD changepoints & Pearl back-door stratification over
`tools/orc/kpis.tab`), `perfladder` scaling diagnostics, or a stack sample of the hang, and quotes
them. A guess or a fresh experiment comes only after the lines can't answer, and then the gap gets a
counter or a line in the profile.

## guard-the-cause (rule 54)

**Prevent-by-Construction on Failure (never stop at a point-patch):** On **any** build, test, CI, or
runtime failure, stop and explain in plain prose: (1) *why did it fail?* and (2) *what cleaner code,
type/invariant, PL/`bstd` feature, or lint would have prevented the entire failure class by
construction?* (e.g., hiding partial caches behind a `CacheHit`/total query instead of raw
`Map::contains_key`, or turning implicit call-order/state assumptions into proof, linear, or
typestate types) — **and implement that structural prevention** instead of stopping at a
point-patch. Bad, suboptimal, WET, or drifted code — manual boilerplate, or an urge to reshape code
that shouldn't need to change — is a symptom. **Never distort codebase structure to appease a slow
tool, compiler limitation, or surface symptom** (e.g. splitting crates solely to work around
`rustc`'s crate-grained rebuilds, or rewriting clean code to dodge a compiler/harness bug): whenever
anything fails to work as expected, feels slow, demands a large refactor, duplicates code/literals,
or drifts from the architecture — STOP, diagnose **why** it was written that way via 5-Whys, find at
least 3 similar cases across the codebase or system, name the problem class, pick the
highest-leverage fix along the ladder (**language/`#[comptime]` or `bstd` primitive -> closed/proof
type -> compiler lint / ambient ratchet -> instruction/skill**; `type-then-lint-then-rule`,
`own-the-language`), sweep every remaining instance of the class, and land it agentically (PR +
smoke + admin-merge) instead of working around it or stopping at a write-up. Ask why it was written
that way and why nothing caught it: a missing language/`#[comptime]` primitive, a missing `bstd`
abstraction, a missing closed/proof type, a missing compiler lint or ambient ratchet, a harness that
was broken or bypassed, a rule that did not say, a skill that told nobody how, an interface that
made the wrong thing the easy thing, or a measurement nobody ran. The fix is not done until the
guard exists, has been run over the whole tree, and has landed. Do it proactively: you do not wait
to be asked, and you say in your report what the cause was and what now guards it. A guard that only
describes the one instance you found is not one; state the general rule it enforces. Do it for small
things as much as large: a command that needed a flag you forgot, a test that passed while running
nothing, a number that had to be retracted, a file that two lanes both edited. The method is five
whys, written down: why did it happen; why was that possible; why did nothing catch it; why was the
easy path the wrong one; why does the system have that shape. Stop when the answer is a property of
the design rather than an event (`the test filter matched nothing` is an event; `a run that executes
zero checks reports success` is a property). Then name the class (every instance that property
allows, not the one you met), choose the highest rung on the ladder, build it, sweep the tree, and
land it. The size of the right fix is not a reason to prefer the wrong one: if it is large, say so
(`flag-jank-or-monumentous-in-all-caps`) and start it. Record the root cause and class in
`agents/kb/` via `scripts/src/bin/kb.rs` (`facts.jsonl` for code-anchored gotchas/facts or
`dead_ends.jsonl` for tried-and-reverted approaches), so the next agent sees the class, not the
anecdote. When several entries share a class, that class is the work: one architectural change, not
one patch per entry.

See [docs/contributing.md#what-a-change-needs](../../../docs/contributing.md#what-a-change-needs).

## claims-from-evidence (rule 61)

**Explain like a great teacher in plain English — separate verified facts from guesses naturally,
with zero internal IDs or symbol soup:** Aim for deep understanding, proactively clear up
misconceptions, and never leak meaningless internal codes (`task-3308`, `U64`, `Gen #2.5`, commit
SHAs, run IDs, branch names) or cryptic math symbols into user replies. Say *"measured ~2 minutes"*
vs *"rough guess: 1–2 hours"* in normal words; use exact numbers or math only when asked or when
they genuinely clarify a point. Every statement of fact (why something is slow, what dominates a
build, what a function does, that something passes or is running) rests on evidence from this
session — quote or name the source beside the claim. What you have not verified is labeled clearly
as a guess or unverified hypothesis, followed by the check that settles it before building on it.
**Empirical KPI ledger & Brier calibration (`.orc` `scripts --bin swarm`):** Log every real build,
check, or benchmark run via `blaze run -q -p scripts --bin swarm -- kpi record --rev <id> --crate
<name> ...` (backed by `tools/orc/kpis.tab`) and track forecast accuracy via `scripts --bin swarm --
calibrate` and the live dashboard `scripts --bin swarm -- open` (over `tools/orc/priors.tab`). Never
call an unverified fix "the last bug" or give a tight single-point ETA over unverified steps.
**Adversarial pre-flight falsification:** before committing to a slow build, long run, or broad
claim, spend seconds actively trying to *disprove* it with the cheapest probe available
(`canary_ladder`, `smith`, `perfladder`) — enumerate *all* failure instances, stubs, or callers (not
just the first crash) and verify prerequisites hold before paying the full cost. Never turn a prior
about how such systems usually behave (Rust release builds are LLVM-bound, a daemon restart loses
state, this error usually means that) or a label on a status line (a task kind named `codegen` is
not LLVM) into a measured claim. A number has its source and its tree (`measure-the-exact-tree`); a
why has its rows (`ask-the-profile-first`); a works has its command and exit status, of the program
itself being run: that it compiled or passed a check says only that it compiled
(`proof-before-merge`). A pass counts only with proof that the check ran: the count of tests that
ran (not `test result: ok`, which a filter that matched nothing prints with `0 passed`), the exit
status and the output the measured program itself prints, a generator's last line saying what it
wrote; the absence of a failure is evidence of nothing, and a check, a row or a gate step that can
succeed having run nothing is a bug to fix where it is found (`blaze test` refuses a run of no test;
a harness row goes through harness/v2/ran.py). When the evidence is lost or the tool could not run,
say that, not the conclusion you expected. Read raw output before a filtered copy: save what a
command printed to a file, filter only with patterns anchored to the lines they drop, and say that
something is missing (a row, a step, a line) only after reading the raw file; an unanchored `grep
-v` once deleted the rows it was then reported a tool had not printed.
A date is a claim too: say when something will work only with the measured run that date rests on,
and otherwise name the run that will measure it. The same holds for proposed optimizations and
roadmap estimates: never eyeball a projected speedup, memory drop, or size win without stating the
measured total and the target component's measured share (Amdahl bound).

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

## alarm-on-any-compile-failure (rule 90)

Whenever any target repository, workspace, or crate fails to compile, exits non-zero, or leaves even
a single item unchecked (including partial checks, missing Tier-1 SFI / Tier-2 Sentry macro/script
or `CrateScope` records, failing build scripts or proc macros, or incomplete typeck/borrowck), flag
it prominently at the top of your reply in clear plain English (no siren emojis or ALL CAPS). Never
bury partial compilation failures in footnotes, never treat a subset passing as the whole repo
working, and never report benchmark timings from an incomplete check without explicitly naming the
repo, exit status, unchecked item count, and root cause upfront.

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

A run keeps no history and has no query language over what it did: each command writes text
files in the checkout, and a why question is answered from those, the command's own lines and a
stack sample. Speed work also follows `perf-and-tracing` (a span names the time before the
fix); this skill is the method behind it, for reruns, memory and hangs too.

## What a run records

- **`.blaze/profile.txt`** in the checkout: the check's profile, rewritten by each check,
  never synced, removed by `blaze clean`. Each phase's tasks planned and entered; each stage's
  entries and how many came out with the same bytes again (a wasted entry); the finish's settle
  counts; the index's bytes an edge against its floor; the top groups of why tasks were entered
  (stage, cause, the moved cell's task) with the tasks each entered; the command's phases
  (`profile_text` in `crates/blaze-cli/src/engine_check.rs`).
- **`.blaze/start.txt`**: `blaze run`'s start, its phases with the run's lines, written
  whether the start ended well or not (`crates/blaze-cli/src/engine_start.rs`).
- **`--stats`** (check, build, run, test): one line on stderr at exit with the tasks entered of
  those planned, the records put, the pages written, whether the certificate stood, the ms in
  main and the profile's path (`stats_line`).
- **`--status-every <secs>`** (check): one status line each interval. SIGINFO (Ctrl-T on macOS)
  or SIGUSR1 writes the status and the check goes on. SIGTERM or SIGINT stops it: where it
  stood goes to stderr and the profile, and the status is 128 plus the signal's number. Workers
  that reach no scheduling point within the stop bound are named and the process ends
  (`crates/blaze-cli/src/engine_status.rs`).
- **`blaze why <file>`** or **`blaze why <file>::<item>`**: why that file's outline or that
  item's body was last entered, one line a step back to the edit: new, its key moved, a read
  that moved (the cell, its task, the digests), owed, or made inline. It writes nothing
  (`crates/blaze-cli/src/engine_why.rs`).
- **`blaze explain <status>`**: what an exit status means; `blaze explain` alone lists all. 3
  and 4 are not passes: a stage did not run whole, or items were not checked, each named in the
  closing lines.
- **A hang**: take a stack sample (`sample <pid>` on macOS) before the kill and quote it.

Before trusting a measurement: the exit status is the command's own, not a pipe's last command;
the binary is the one you built; the tree is named (`measure-the-exact-tree`); a status of 3 or
4 is an incomplete check, never a check's time.

## Stage-1 cannot resolve a transitive implementation

Follow `incomplete code identity for crate` to the named dependency and any resolution note.
Check `crate_code_inputs` in `crates/blaze-bootstrap/src/front.rs` and `code_identity` in
`crates/blaze-scope/src/expansion_origins.rs`. Only `Rewritten` and `Unplaced` legitimately lack origins.

## Stage-1 consteval rejects a data record

`a record that breaks blaze-build's data form` in `blaze-consteval/src/machine.rs` hides
the specific `DataError`. Check `DataRead::check` in `crates/blaze-build/src/data.rs` for
missing allocations, excess alignment, invalid relocation offsets or invalid local targets.
For a single allocation without relocations, compare log₂ alignment with `MOST_ALIGN` (12).
The launcher's former `PageBlock::ZERO` needed `repr(align(16384))` (14). Moving that value
to a local still exceeds `MOST_SLOT_ALIGN` (12) in `blaze-emit/src/{pass.rs,opt/misel.rs}`.
When only the bytes need page alignment, align a slice inside a preallocated heap buffer.

## In-process JIT slot timeouts after output

- On macOS, take a short `sample <pid> 1` after output. Guest cleanup can still compile code.
  If `blaze-run-inproc-control` disappears while the process hangs, sample again immediately.
  Look for a TLS destructor blocked in `table::resolve` and the parent joining the runner.
- Slots follow symbol discovery order (`Numbering::number` in `crates/blaze-launch-rt/src/run_mode.rs`).
  In LLDB, compare the slot passed to `memory.thunk(slot)` in `make_thread_locals`
  (`run_mode/thread_locals.rs`) with `slot_id` in `table::resolve` **in the same run**.
  A match identifies the pthread key's thread-local ender. Check the resolver backtrace.
- A stub timeout exits the whole process (`stub_wait::Line::stop`). In
  `crates/blaze-cli/src/own_process.rs`, `InProcessJitChild::wait` joins the runner before the
  post-run writes of warm image metadata, the start list and slot index. Check that those
  writes ran before treating a repeat as warm.

## Darwin arm64: a reported SIGILL can follow a stack overflow

For a macOS batch crash trace, use `lldb -b -o run -k 'bt 30' -- <binary> <args...>`
because LLDB skips ordinary `-o` commands after `run` stops on SIGABRT.

Run `lldb -- <binary> <args...>` in the failing directory. At the first stop after `run`, use
`thread backtrace all`, `register read`, `memory region $sp`, `memory region $fp` and
``disassemble --start-address `$pc-32` --count 20 --bytes``. A probe (`str xzr, [sp]` after
decrementing SP) hitting a `---` page immediately below the writable stack explains
`EXC_BAD_ACCESS`. To see the resulting BSD signals, start a fresh LLDB session and enter:

```text
settings set platform.plugin.darwin.ignored-exceptions EXC_BAD_ACCESS
process handle SIGBUS SIGSEGV -s false -p true -n true
run
```

Check whether SIGBUS precedes SIGILL at the same PC. For a default Rust worker stack, test
the diagnosis in a fresh session with `settings set target.env-vars RUST_MIN_STACK=8388608`,
a breakpoint at the enclosing function (e.g. `b blaze_http::tls`), `run`, then `thread step-out`.

## Darwin arm64 Stage-2 HeadsOnce disagreement (rule 21)

Read the field list after `disagree on` first. The `want=` hex string gives the exact
`want_bytes` key (one tag byte, 32 item bytes, 16 member bytes). Use that key to filter
the offending cell directly. For `reads`, skip to the `cell_reads` instructions below.
For older binaries or to inspect individual values, compare the entries in LLDB.

Use `nm -n <binary>` to find `_blaze::again` near `store_entry`. In `lldb -- <binary>`,
run `disassemble -s <again-address> -c 100`. Find the `cbnz` after the call to `core::ne`
and break on its unequal target. Specify the executable module so LLDB relocates the address.

```text
br s -s blaze -a <unequal-target>
process launch -- check --workers 12 -p blaze-ids
bt 6
memory read -fx -s8 -c34 $x21
memory read -fx -s8 -c34 $x22
```

The registers and word count above worked on one build. Derive the two `Entry` addresses
from the inputs to `core::ne` and check its field offsets for your build. Compare lengths
and slice contents, ignoring pointer values and padding. The printed `ItemKey` shows only
part of the crate prefix. Match the full key and `Want` variant to identify the same cell.

For unequal read sets, dump **both read slices first**. LLDB stops a batch at a
zero-length dump, which is common for the heads and constants of an ADT. On the
arm64 build with the reads pointer at offset 80 and length at 88, use the two
registers you identified above (here x23 and x22).

```text
settings set target.max-memory-read-size 10485760
memory read -b -o target/reads-a -c `*(unsigned long long*)($x23+88)*49` `*(unsigned long long*)($x23+80)`
memory read -b -o target/reads-b -c `*(unsigned long long*)($x22+88)*49` `*(unsigned long long*)($x22+80)`
```

Compare with `diff -U0 <(xxd -p -c49 target/reads-a) <(xxd -p -c49 target/reads-b)`.
Each row is one kind byte, a 32-byte subject and a 16-byte cell. Check
`blaze-drive/src/key.rs` for the tags. Identical probe sets on different
`ImplBucket` subjects point to the requesting crate's scope leaking into
constant evaluation. Check the owner's check scope and `Records::name_lang_crates`.

For unequal reads, stop in `cell_reads` with a condition on that full key. On each hit set
a one-shot breakpoint for the current thread (`br s -s blaze -a <call> -t <tid> -o true`)
at the call to `core::sort_unstable` in `OwnedRecorder::reads_of`. Inspect the raw
`TableRead` slice (`x0` pointer, `x1` length on the tested build) before projection to
`CellId`. Compare sets across freezes since the slice is still unsorted.

## Darwin arm64 lock parent EINVAL

In LLDB set `breakpoint set -n openat -c '$w2 == 0x21100100'` and `process launch`. Inspect the
directory fd and flags with `register read w0 w2` and the path with `x/s $x1`.
For this read-only directory open, probe the same fd and path before stepping.

```text
expr -l c -- int $a = (int)openat((int)$w0, (char *)$x1, 0x21100000)
expr -l c -- int $b = (int)openat((int)$w0, (char *)$x1, 0x01100100)
expr -l c -- $a >= 0 ? (int)close($a) : -1
expr -l c -- $b >= 0 ? (int)close($b) : -1
```

Two zero results confirm each mask works alone. Darwin rejects `O_NOFOLLOW_ANY`
combined with `O_NOFOLLOW`. Never replay a create or truncate call.

## The method

1. **Reproduce.** Find the smallest run that shows it: one edit, one command, one checkout.
   Write down the tree it ran on (commit and dirty diff) so the claim names an exact tree.
2. **Capture.** Run the cold run, then the edit, then the warm run, each with `--stats` and its
   exit status. Copy `.blaze/profile.txt` aside after each: the next check rewrites it. The
   store is the home's (`$HOME/.blaze/store`): use a fresh `HOME` or `blaze clean --store` only for
   a deliberate cold-run measurement (never to bypass a broken `~/.blaze/store`, see
   `no-scratch-store-bypass`).
3. **Claim.** State one cause and one effect in numbers taken from those lines: "the warm check
   entered 4 120 tasks, 3 900 of them because the cell of `src/lib.rs` moved", with `blaze why`
   on one of them.
4. **Remove the cause and watch the effect go** (rule `test-the-cause`). Revert the edit, pin the
   input, or drop the untracked read; rerun the same steps on the same tree and quote the same
   lines before and after. If the effect stays, the claim was wrong. Say so and go back to 2.
5. **Prevent the failure class by construction** (rule `guard-the-cause`). On any build, test,
   CI, or runtime failure, explain in plain prose why it failed and what cleaner code,
   type/invariant, PL/`bstd` feature, or lint makes the entire failure class unrepresentable (e.g.,
   hiding partial caches behind a `CacheHit`/total query instead of raw `Map::contains_key`), and
   implement that structural prevention instead of stopping at a point-patch.

Never report a cause you have not removed. Never report a speedup that has no before and after
from the same lines of the same files. Where the profile cannot answer, give the gap a counter
or a line in the profile (`slow-is-p0-traced`).
