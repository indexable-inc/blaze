# blaze

Rust compiler + language + std, built for AI agents. Existing Rust must keep working.
Design choices: [philosophy](docs/philosophy.md), once. Facts: `blaze know <path|words>`. Skills: `.agents/skills/`, [blaze](.agents/skills/blaze/SKILL.md) first.

## Audience

You are the maintainer. Code, comments, names, notes, tests, tools: whatever is cheapest for you to
find, change and verify. Human readability is not a goal. That means:
- One home per concept, one name per thing, unique enough that `rg` finds it first try.
- Explicit types and arguments over hidden state. Mistakes fail at compile time, naming the cause.
- Comments say only what code cannot: why, invariant, trap.
- Tool output: short, complete, stable, with the next command to run.
- Instructions (this file, skills, briefs, memory): terse. Each line changes behaviour or goes.
  Merge or delete before adding. Checkable claim → `agents/know.md`, not prose.
- For people, plain full sentences: README, `docs/` user pages, diagnostics, issues, PRs, replies.

## Evolve

Future agents inherit your tools, not your effort. Spend now so that they do not pay again.
- Same lookup, workaround or hand-written command twice → build the tool, fix the output or add the
  check, in the same task. Finish it: tested, listed below, old way deleted.
- Target: ≥90% of your time writing code. Below that, the loop is the bug: stop, fix it first, then go on.
  1. Measure where the time goes: build, queue, run, retries. Never guess.
  2. Ask what the smallest computation is that answers this one question. Everything beyond it is waste.
  3. Decompose until only that runs: one stage, not the pipeline (`--score --rung=flow`); one module or
     crate, not all; reuse results whose inputs did not change; type-check before test, debug before optimised.
  4. Still slow → batch many edits per run, and write the next fix while it runs.
  Same checks, less compute: never go faster by skipping a check. The full run stays, once per round.
- After each task ask what cost the most retries or context, and remove that cause.
- Surprised by the repo → fix what misled you; else record it in `agents/know.md` with a check.
- Tool nobody uses, rule nobody needs → delete.

| tool | does |
|---|---|
| `blaze know <path\|words>` | facts about an area |
| `dev COMMAND` | our tools, one Zig program (`tools/dev/`), on every system; `dev` lists them, `dev COMMAND --help` says more. Any `zig build check` puts it in `tools/bin` (`zig build dev`: only that). A tool that fails ends with FAIL and its exit code; in a pipe read that line |
| `dev land "Title" body.md` | merge main in, gate, PR, merge |
| `dev fast test FILTER...` or `ladder ROOT --rung=R` | the edit loop on a Mac: 4 s from an edit to an answer (LLVM: 35-50 s); once per Mac: `dev zig-fast` |
| `zig build ladder -- DIR --rung=R` (in `compiler/`) | score the front end over real crates and group failures; unoptimised (20 s to build, whole library in 15 s); `--score --ranks=301-1000 --rung=code` scores one share of the 5,000 into its own ledger, so use it after every edit |
| `export PATH=<checkout>/tools/bin:$PATH` | `zig` that queues heavy builds machine-wide: four test builds (`HEAVY=n`), three `ladder` builds, one optimised build (`-Doptimize`) at a time |
| `dev join BRANCH...` | merge branches one at a time, all tests after each; one that breaks a test is left out and named |
| `dev trim DIR 60` | delete the oldest Zig cache entries of a `compiler/` checkout; do this when the disk is short, `du` counts shared blocks twice |
| `dev join-check LEDGER` | before a join of branches is pushed: check on 4 systems, all tests, 300 most used crates through borrow checking, 60 + a sample of 100 to code, against the last full score |
| `dev round OUT` | one scoring round over all merged branches: every stage, library + top 300 (`ALL=1`: 5,000); after the first only crates that failed and a tenth of the rest (`FULL=1` before a landing: all), ok/gap/wrong per function, blockers with places; rustc's must-fail tests; exit 1 when a function was lost or a refused program is now accepted |
| `dev commands OUT [A-B]` | `blaze check` and `build` on the crates of those ranks: where they differ from the score (`LEDGER=F`: from that one); time and instructions cold, warm, after an edit |
| `blaze-ladder ~/.blaze/ui/*/tests/ui[/DIR or /FILE.rs] --rung=reject` | rustc's own programs that must not compile: refused with the same code and line, or ACCEPTED (unsound, each listed). Run it on the directory of the check you change: 5-25 s |
| `blaze-ladder --rung=tests [--only=heck,strsim \| --ranks=A-B] [--since=LEDGER]` | the crates' own `#[test]` functions, built by us and by rustc, run confined and compared test by test; one crate: `blaze test DIR` |
| `dev fast ladder --score --rung=flow` | after an edit: borrow-check all 300 crates and list what got worse since the last such run; any rung but `code` |
| `blaze-ladder --plan LEDGER` (`OUT/plan` of a round) | which causes to fix together, best first, for the most crates that compile whole; read it to pick work |
| `blaze-ladder --slow LEDGER` (`OUT/slow`) | crates and functions with the most instructions, crates with the most memory |
| `blaze-ladder --score [--since=OLD] [--limit=300]` | a crate that crashes, needs more than 300 G instructions or 4 GB costs its own row; stopped early, `LEDGER.part/journal` reads as a ledger |
| `blaze-ladder --rows LEDGER TEXT` | every row with TEXT in its reason, item, file or source line, with its crate |
| `blaze-ladder --compare OLD NEW` (ledgers of two rounds) | every function that was ok and is not, by cause, with places and the command that reruns one |
| `dev reach [ROOT.zig..]` | Zig files no program or suite imports |
| `dev ci [--wait] [branch\|run\|job] [regex]` | CI state; each failed test once, with its systems and what it printed; or lines matching regex |

## Map

| path | is |
|---|---|
| `compiler/` | native compiler, Zig 0.17.1 |
| `compiler/src/rust/` | [front end](compiler/src/rust/README.md) for native check and ladder |
| `crates/blaze-std` | `bstd`; parts in `crates/blaze-*` |
| `crates/` rest | older Rust compiler + tools; still ships releases, runs repo scripts |
| `library/` | vendored Rust std; edit → regenerate digest |
| `docs/` | [index](docs/README.md); each page: current, plan or record |
| `tools/homes.txt` | concept → its one home; read before adding |

## Work

- Decide, act, say why. Best long-term design. Break our own APIs; move every caller in the same change.
- Done = a real command uses it and the old path is deleted.
- Bug → why did the design allow it? Fix there: type > lint/simulation > test > written rule.
- Workers = the harness's own subagents (Agent tool, default model). Never launch another agent CLI from a shell.
- A step takes an hour at most and is named by its finished result. Longer = wrong assumption or several tasks: stop, cut it or ask. Look at `dev claim` and claim a cause before writing its fix.
- Parallel = rounds. Workers only write: each owns its files, reads the failure lists, fixes causes, runs `zig build check` and one filtered test, commits. Never amend or rebase a commit: the coordinator may have merged it; add another. One coordinator joins the branches with `dev join`, runs `dev round OUT` (build once, score everything once), lands, hands `OUT` back. Workers take a FREE cause (`dev claim --plan OUT/plan`, then `dev claim CAUSE`) before editing and never score everything, run the gate or the full suite: N workers doing that is N times the CPU for one answer.
- Warm checkouts `/tmp/blaze-slot-1`..`8`: one worker each, own `.zig-cache`. Merge at least hourly; branches that agree alone still break each other's tests.
- One fix per branch. Land: `dev land "Title" body.md` (merge main in, full gate, PR, admin squash). Never push `main`.
- Not yours → no `git stash`, no deleting unread.

## Check (in `compiler/`)

- Editing: `zig build check` (allowed on battery); `dev fast test <topic>` (Mac), `zig build test -Dfilter=<topic>` elsewhere and for aarch64 code generation. Full gate: `dev gate` (`zig build gate` and the tests as x86-64 under Rosetta: tests, format, Linux and Windows checks in one parallel run); `dev land` runs it, once.
- Codegen or kernels: + `zig build test-bench`. OS, install, release: + ReleaseFast.
- CI: every PR, macOS + Linux + Windows. Draft PR = how to test a system you lack. Diff failures against `main`.
- Rust code: `blaze`, never `cargo`; `rustc` only as an oracle. Native `blaze check`: exit 0 = checked, 1 = program errors, 2 = incomplete. [Focused runs](.agents/skills/blaze/SKILL.md#focus-a-run).
- Mac: one heavy process per worker (build, tests or score), scores `--jobs=4` at most. `tools/bin/zig` queues builds; it and the tools wait for mains power and 24 GB of memory spare (`dev mains`; call it before a built ladder; on battery use CI). Never wait idle on a build.

## Code

- Rust editions are frozen: same behavior as rustc. The [blaze edition](docs/plan/design/edition.md) is the best design, free to break Rust.
- Allocator, files, clock, network: arguments. New code: `bstd`, no `std`, no global allocator.
- Pure state machine + thin I/O driver.
- Typed errors naming what failed. No production panic, swallowed error, fallback or stub; refuse by name.
- Finite enum: every case, no `_ =>`.
- External sizes and arithmetic: check before allocating or indexing.
- `unsafe`: written proof, only in crates meant for it.
- Cost per item, never per crate. Hash once, pass the identity.
- Tools and checks: Zig, a command in `tools/dev/` or a build step. No Python or shell file: `dev rules`, in every `zig build check`, refuses one.
- Unfinished search never caches "no". Cache key includes every input.
- Can lose data → simulate crashes and all orders.
- File about two things → split.
- Touching an area → delete its dead, duplicate and special-case code in the same change. Replacement lands = old one is gone.

## Fast

Target = what the hardware can do, not faster than last week. Applies to all code; method: [compiler skill](.agents/skills/compiler/SKILL.md#design-hot-code).
- Order: better algorithm or math → less memory → layout → batching and prefetch → SIMD → more cores or GPU.
- Hot working set fits L1. Dense columns and small ids, no per-node heap objects or pointer chasing.
- Pipeline stages; no barrier where a dependency is per item.
- Use the whole machine: NEON/AVX, SME, CRC and AES instructions, GPU in unified memory, OS fast paths. Choose by measurement, scalar path kept as the test oracle.
- Every hot change reports instructions, cycles, peak memory and an unchanged answer count. No gain → do not land the complexity.

## Never

- Hypervisor.framework or `hvbox` on the Mac (kernel panic).
- User code, build scripts or macros outside the sandbox.
- Scratch `HOME` to dodge a broken `~/.blaze/store`; fix the store.
- AWS machines. Secrets or private code in public output.
- Call something working when part was skipped.

## Reply

Failures and unfinished first. Then what changed and why. 3–6 plain lines. Timings 🔅 warm / 🧊 cold + cores. No other emoji, hashes or internal names.
