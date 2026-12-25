# Native compiler

Build with `zig build` here (Zig 0.17.1) to get `zig-out/bin/blaze`. To find where to fix something, [look up the symptom](README.md#where-to-change-things). A test for an incremental bug includes the edit and checks what is rebuilt. Before submitting run `zig build quick`. The `quick` job of a pull request warns if the last `ci` or `archive` run on main failed. Open that run: repair it, or see that somebody does, before you merge more.

## TigerStyle

Write Zig as [TigerStyle](https://github.com/tigerbeetle/tigerbeetle/blob/main/docs/TIGER_STYLE.md) says: safety, then speed, then comfort. If the code beside yours does not, do not copy it: write yours right, and fix what you touch. What it means here:

- **Assert what must hold**: arguments, results, and what a phase hands to the next, two per function on average. Check a property in two places, such as before a write to the store and after the read. Assert sizes and relations of constants at compile time. Write `assert(a); assert(b);`, not `assert(a and b)`.
- **An assertion is for a fault of ours**, and it stops the program, in a release too: no verdict is better than a wrong one. Wrong input from outside is an ordinary error with a message. If a type can say it, use the type.
- **Everything has a limit**: each loop, queue, depth and size. Reaching it is an error that names the limit. `while (true)` says beside it why it ends.
- **No recursion on input.** A deep program must not overflow the stack: use a list of work, or a depth that is counted and refused.
- **Handle each error.** No `catch {}`, no `catch unreachable` without the reason as an assertion, no `anyerror` where the set is known.
- **Decide above, work below.** The caller holds the branches and the state. The helper is pure and takes many items at once. If a function does not fit in 70 lines, look for the second idea in it.
- **Sizes are explicit.** `u32` for what is stored or counted, `usize` only to index. A name ends in its unit: `size_bytes`, `wait_ms_max`. Index, count and size are three things.
- **Do not react, take turns.** Collect events, then handle a batch. Input and output, time and randomness come in as values, so that a run can be [simulated](#determinism).
- **Memory belongs to a phase.** We cannot fix it all at the start, as the input decides. Each phase has one arena with a bound, and nothing is freed in the middle.
- **Say why.** State conditions positively, `index < count`, and handle the other side as well.

## Determinism

- The same inputs and seed give the same behavior and verdict, whatever the clock, load, worker count or completion order. Inject clocks and randomness.
- Bound work by input size or explicit fuel per logical step, and test exhaustion. Elapsed time, a sleep or a race winner never decides what is correct.
- Report cancelled work as incomplete, never as a rejection, and never cache it.
- A cached answer equals a fresh one, after any edits, in any order of threads, and after a crash at any point. Whoever changes what is stored or reused adds that case to the simulation. A failure is a seed, and the seed becomes a test.

## Evidence

Choose a [test by what could go wrong](testing.md).

- Test observable behavior and invariants. Require identical bytes only where the contract does (wire format, digest, reproducible build).
- Say that a language form is supported only after Blaze compiled a minimal example in that edition.
- For a verification claim, name the checked representation and the trusted steps. Separate proved, compiler-derived, tested and unknown.
- For a known failure, name its owner and cause. Remove the entry when the test passes. For a bug in a real project, run that project's tests with Blaze.

## Focus a run

- Run [compiler commands](README.md#build-and-test) here. Repeat `-Dfilter` for the union of matches. Check the skip list.
- For test reuse, see [passed.zig](src/project/passed.zig). For session reuse, compare edits with fresh runs using `BLAZE_JOBS=4 zig test tools/session.zig` after `zig build user`.
- On Apple silicon, supply SDK headers as in [archive.yml](/.github/workflows/archive.yml). Run `zig libc > .zig-cache/libc.txt` once the cache directory exists, then `zig build user -j4 -Dtarget=aarch64-macos -Dversion=0.0.0 --libc "$PWD/.zig-cache/libc.txt"`.

- After codegen or kernel changes add `zig build test-bench`. After OS, install or release changes also test with `-Doptimize=fast`. For systems you cannot test, label the pull request `ci:windows`, `ci:macos`, `ci:linux` or `ci:all`. For some tests alone: `gh workflow run some-tests.yml --ref BRANCH -f filters='rust.host,a block for Linux' -f systems=linux`.
- A shared job limit N needs `BLAZE_TEST_JOBS=N BLAZE_JOBS=N zig build test -jN`. The test runner, compiler and build each have their own pool.
- On a Mac run one heavy process per worker. Heavy tools wait for mains power and 24 GB of free memory. In a pipe, read the final FAIL line and the exit code. Low disk: `dev trim DIR 60`.
- Never work around a broken `~/.blaze/store` with a scratch HOME. Fix it.
- After merging tests or moving files, `zig build structure` checks imports and generated lists. Refresh stale lists with `zig run lists.zig -- src --write`.
- With several workers, one coordinator merges with `dev join`, shares one `dev round OUT` score per round, and runs `dev join-check LEDGER` before pushing. `dev claim --plan OUT/plan` shows free causes. Workers run `zig build check` and one filtered test, name the [switch](tools/dev/switches.txt), and never score everything.

## Trace a wrong result

- Start with the failing generic arguments. Find the first wrong value in the typed body, its instance, IR before and after optimization, then machine code.
- Test each primitive from two unrelated callers. Cross width, sign and overflow boundaries in [scalar tests](src/rust/code/native_test.zig).
- For stale results, vary one input at a time. Check the [facts callers use](src/codegen/fn_summary.zig) separately from the callee's body.

For macOS sample profiles use `blaze build --opt speed --profile-map MAP`, then `sample PID 10 -file REPORT` on the running sandboxed program. `dev profile MAP REPORT COUNTS` checks the image UUID and maps sampled PCs to functions. Use fresh paths and a complete report. `blaze build --opt speed --profile COUNTS` treats unseen functions as cold. Use a representative run.

For native optimisation evidence see [the explanation format](src/ir/explain.md). `dev explanation FILE...` reports unknowns by goal and pass.

## Score the front end

- Choose a [ladder rung](src/ladder/mod.zig). After changing a refusal, check the affected Rust UI directory with `--rung=reject`. Compare a crate's tests with rustc using `--rung=tests`.
- On a Mac, `dev fast ladder --score --rung=flow` compares the first 300 crates with the previous score. The fast build has no target for the run rung.
- Before starting a built ladder on a Mac, run `dev mains` and limit the ladder to four jobs. If interrupted, read `LEDGER.part/journal` for completed crates.
- Compare the score with actual checks and builds using `LEDGER=FILE dev commands OUT`.

## Measure work

- Save both streams of `zig-out/bin/blaze check DIR` cold, unchanged and after one edit. Alternate builds in both orders with fixed caches and workers.
- Profile a phase over five seconds cold or 100 ms warm. On a Mac use `sample PID 8`. If output ends but the process stays busy, sample cleanup and look for deferred work.
- Compare runs with `/usr/bin/time -l` on one core, then all cores. Report code and file sizes separately.

## Design hot code

Pay per item and pipeline: no barrier per crate, no heap allocation per node. Report instructions, cycles, peak memory and an unchanged answer count. Drop complexity that gains nothing. `dev versus` compares whole programs with Blood on Apple silicon: claim only what [its table](tools/dev/bench/README.md) says. `dev asm-diff A B --run "ARGS"`, or a `row-NNN.json` that `dev versus --artifacts DIR` wrote, says where the machine code of the first program is worse than that of the second, the most costly first, with the likely cause. Start there when a program is slower than its rival.

1. Estimate cost from bytes divided by bandwidth and cycles per item. If far above that floor, change the algorithm first. Check shortcuts against the full algorithm on random input.
2. Compare 10 and 100 equal-sized items. Keep bytes hashed and outlined per item flat.
3. Cut memory traffic. Pack flags, separate cold fields and scan dense columns of small IDs. If misses dominate, batch eight lookups and prefetch the next batch.
4. Vectorize uniform loops and compare with a scalar implementation. Then split whole items across workers, heaviest first. Keep writes on separate cache lines and merge once. Count GPU transfer costs.

## Keep it simple

- Run `dev tidy` before a commit, never `zig fmt`: it breaks lines at 120 columns and gives one name to one path, and `zig build quick` refuses anything else. `dev tidy --strings` finds strings that need a name, `--name PLAN` puts it in.
- `dev ask names [--apply] [--small] [--with codex] FILE|DIR...` finds unclear names of locals in `.zig`, `.rs` and `.bl`, asks a model for better ones, puts them in place and takes back a file that then does not compile. It uses the account that `claude` or `codex` is signed in with, and asks a question once. For another kind of question write a finder and an edit like `ask_names.zig`; `model.zig` makes the schema of the answer from a Zig type.
- Write new tools and checks in Zig, under `tools/dev/` or as build steps.
- Comment only why, invariants and traps. Machine output is stable, unwrapped and free of escapes.
- Remove dead and duplicate paths: `dev jank` finds clones and nested decisions, `dev reach` unimported files, `dev jank --unused` what no program or only a test uses. Code is done when a real command uses it.
