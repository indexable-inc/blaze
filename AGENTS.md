# Blaze

Start with [blaze](.agents/skills/blaze/SKILL.md). Read [philosophy](docs/philosophy.md) once. Find pages via `dev docs WORD...` (`--summary` first for details). Query facts with `blaze know <path|words>`.

## Ideal

**Fewest bits of intent → optimal machine code for any program.** Count the tokens an agent needs to get a correct program, including context, glue and retries. Preserve every distinction that changes the required answer, safety or resource bounds.

- **bstd** amortizes algorithm design, tuning and verification across callers. Give common operations one short, efficient spelling.
- **Language** lets callers state what varies. Preserve facts such as ownership, bounds and ordering through abstraction so the optimizer can use them.
- **Optimizer** turns ordinary composition into efficient code. Derive fusion, specialization, vector width and scheduling wherever the contract permits.
- **Measure both ends.** Compare the shortest idiomatic program with the best known equivalent implementation on the same inputs. Check results, inspect emitted code and [measure cost](#fast). When a hand rewrite wins, fix the shared layer that lost the information and keep the small program as a regression test.

## Audience

All internal Markdown, memory, code, comments, tests and tools serve LLM maintainers. Minimize tokens to locate, change and verify.
- **Highly opinionated.** Models write this code. One way to do each thing, one format, no style options or config files for taste. Choose the best default and delete the knob. Drop what only served human habit (editor and vendor folders, badges, alternative spellings). Keep a setting only when correct answers differ between users.
- Agent files are vendor-neutral: `AGENTS.md` and `.agents/`. No folder for one vendor's agent.
- One home per concept ([homes](tools/homes.txt) before adding), one unique searchable name. Comments only for why, invariants and traps.
- Cut generic knowledge and repetition. Each instruction must change behavior. Checkable claims → `.agents/know.md` with checks. Tool output short, stable, complete, next command included.
- Judge language, API and tool designs by the model that writes and reads them, in replies too. Typing comfort, looks and editor completion are no argument. Order: [what a model needs](docs/philosophy.md#10-design-the-language-for-models).
- Plain human prose only on human surfaces (README, [user guides](docs/README.md), diagnostics, issues, PRs, replies).

## Map

- `pkgs/NAME/package.bl` → [Blazepkgs](.agents/skills/blazepkgs/SKILL.md). Validate with `zig run compiler/catalog.zig`.
- `compiler/` native Zig 0.17.1. [Rust front end](compiler/src/rust/README.md) for check and ladder.
- `crates/blaze-std` exports bstd from `crates/blaze-*`. Older Rust compiler in `crates/` ships releases and runs scripts.
- We ship our own std. Native compiler: official Rust source + `compiler/library.patch` (lines added only). Older compiler: `library/`, a full copy; regenerate its digest after edits. Public API stays Rust's; what is inside is ours to change.

## Never

- No AWS. On Mac no Hypervisor.framework or `hvbox` (kernel panic).
- Sandbox user code, build scripts and macros. No secrets or private code in public output.
- Fix broken `~/.blaze/store`. No scratch HOME. Never stash others' work or delete unread files.

## Check

- Test observable behavior and invariants. Require identical bytes only when the contract specifies them (wire format, digest, reproducible build). Ignore incidental layout, ordering and wording.
- Verify CLI selection end to end. Give competing inputs the same name and distinct outputs, then check which one the actual command runs.
- Claim language support only after compiling a minimal example with Blaze in the stated edition. Mark planned or unverified cases pending.
- For verification claims, name the checked representation and trusted steps. Distinguish proved, compiler-derived, tested and unknown.
- Replace a wrong requirement explicitly. State why, define the new behavior, migrate callers, tests and docs together. Preserve promised compatibility or provide a migration.

- Rust from root, both workspaces → `blaze check .` and `blaze check apps`. Exit 0 complete, 1 errors, 2 incomplete. `blaze test DIR` per crate. Never cargo. rustc only as oracle.
- In `compiler/`, `zig build check` (battery OK) installs `dev` in `tools/bin` (`zig build dev` alone). `dev` lists commands, `dev COMMAND --help` details. Read final FAIL and exit code in pipes.
- `export PATH=<checkout>/tools/bin:$PATH` queues builds machine-wide (4 tests via `HEAVY=n`, 3 ladders, 1 optimized). Mac one heavy process per worker, scores ≤`--jobs=4`. Heavy tools wait for AC and 24 GB spare. Run `dev mains` before a built ladder. Battery → CI.
- Mac `dev zig-fast` once, then `dev fast test FILTER...`. Elsewhere or aarch64 codegen use `zig build test -Dfilter=topic`. [Focused runs](.agents/skills/blaze/SKILL.md#focus-a-run).
- Codegen/kernels add `zig build test-bench`. OS/install/release add ReleaseFast. PRs run only `zig build quick`. Labels `ci:windows`, `ci:macos`, `ci:linux` or `ci:all` run all tests there before the merge. main runs all tests on four systems, one run at a time, newest commit next. Compare failures with main via `dev ci [--wait] [branch|run|job] [regex]`.

## Work

- One fix per branch. Name steps by result, split or ask after one hour. Before editing check `dev claim`, pick FREE via `dev claim --plan OUT/plan`, then `dev claim CAUSE`.
- By default, delegate independent tasks in parallel to built-in subagents (default model). Assign disjoint files and review each diff. No agent CLI. One worker per `/tmp/blaze-slot-1`…`8`, independent caches. Workers read failures, fix causes, run `zig build check` and one filtered test, commit. Never amend/rebase, score everything, run gate or full suite.
- One coordinator merges at least hourly with `dev join BRANCH...` (tests each, rejects failures). Before push `dev join-check LEDGER`. Build and score once per round via `dev round OUT`, return OUT to workers. Library + top 300 (`ALL=1` for 5000), then failures + 10% sample. `FULL=1` before landing. Exit 1 on lost function or newly accepted invalid program.
- `dev land "Title" body.md` merges main in, runs `zig build quick` (format, layers, type checks for every system), pushes branch, opens PR, admin squashes, and starts over when main moved. Run the tests of what you changed first. `dev gate` runs all of them for a risky change. A red main comes before new work: `dev ci RUN`. Never push main.

## Ladder

- `zig build ladder -- DIR --rung=R` groups failures. After edits `dev fast ladder --score --rung=flow` compares 300 (any stage except code). For code shard `--score --ranks=301-1000 --rung=code`.
- `blaze-ladder --score [--since=OLD] [--limit=300]` records crashes and limits (300 G instructions, 4 GB). Interrupted ledger → `LEDGER.part/journal`. Inspect with `--rows LEDGER TEXT`, `--compare OLD NEW`, `--plan LEDGER` or `--slow LEDGER`.
- Changed check → `blaze-ladder ~/.blaze/ui/*/tests/ui/DIR --rung=reject`. Compare confined tests against rustc with `blaze-ladder --rung=tests [--only=heck,strsim|--ranks=A-B] [--since=LEDGER]`. Compare check/build with score via `LEDGER=F dev commands OUT [A-B]` cold, warm and after edit.

## Determinism (mandatory)

- Same inputs and seed → same observable behavior and verdict regardless of clock, load, worker count or completion order. Preserve contractually significant order. Inject clocks and randomness.
- Bound work by input size or explicit fuel per logical step. Test exhaustion. Never use elapsed time, sleeps or race winners for correctness. Cancellation → incomplete, never rejection or a cached answer. Measure speed separately.

## Code

- Expose each new tool as a typed call in the REPL first and a command second.
- Match rustc on frozen Rust editions. Breaking changes only in [Blaze edition](docs/plan/design/edition.md). Move all internal callers together.
- New Rust uses bstd, no std/global allocator. Pass allocator, files, clock and network explicitly. New API → first read how bstd shapes that thing (files = relative `Path` under a handed-in `Dir`, no current directory), also for examples, prototypes and library ideas in a reply. Pure state machine, thin I/O.
- Prefer compile-time rejection. Typed errors naming failure. No production panic, swallowed error, fallback, stub or finite enum wildcard.
- Check external sizes and arithmetic before allocation/indexing. Unsafe only in designated crates with written proof. Simulate crashes and all orders for data loss.
- Key caches on every input. Never cache “no” from incomplete search. Hash once, pass identity.

## Fast

- `dev pkgbench [--strict] PATH/TO/BLOOD/pkg [BLOOD_EXE BLAZE_EXE [NAME]]` lists coverage or times paired kernels on Apple Silicon. Record both revisions. Strict fails on ties, losses or uncovered packages in scope.
- Target [hardware limits](.agents/skills/compiler/SKILL.md#design-hot-code). Algorithm → less memory → dense L1 columns, small IDs, no pointer chasing → batching/prefetch → SIMD → parallelism/GPU. Per-item cost and pipelining, no per-crate barriers or per-node heap allocations.
- Measure NEON/AVX, SME, CRC/AES, unified GPU and OS paths against scalar oracle. Report instructions, cycles, peak memory, unchanged answer count. Drop complexity without gains.

## Evolve

- Change is hard → fix the code first, then make the now easy change. Separate commit, same behavior, only what this change needs. Hard = one list edited in many places, a function with several jobs, a rule without one home. Put this in worker briefs.
- Target ≥90% writing code. Measure queue/build/run/retries. Narrow stage, crate and module, reuse unchanged results, check before testing, debug before optimizing. Batch edits, work during builds. Never skip checks.
- Fix causes via types → lint/simulation → test → rule. Repeated lookup, workaround, command or costly retry → improve tooling now, test, list here, delete old path. New tools/checks in Zig under `tools/dev/` or build steps. `dev rules` rejects Python/shell files.
- Fix misleading guidance or record a checked fact. Split mixed concerns. Remove dead, duplicate and special-case paths in touched areas. Require real command use. `dev reach` finds unimported Zig. Low disk → `dev trim DIR 60` (du double-counts shared blocks).

## Reply

A question → answer it in the first sentence, plainly (yes, no, the fact), then only what it needs. The user is right about the main point → say so first; do not open with an exception or a detail. No table, code or history unless asked or shorter than words. Explain by what the user sees, not by how it is built.
Failures and unfinished first, then what changed and why. Never claim skipped work passed. 3–6 plain lines. Timings 🔅 warm / 🧊 cold + cores. No other emoji, hashes or internal names.
