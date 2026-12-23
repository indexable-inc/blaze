# Native compiler

Build with `zig build` here (Zig 0.17.1) to get `zig-out/bin/blaze`. To find where to fix something, [look up the symptom](README.md#where-to-change-things). A test for an incremental bug includes the edit and checks what is rebuilt. Before submitting run `zig build quick`.

## Determinism

- The same inputs and seed give the same behavior and verdict, whatever the clock, load, worker count or completion order. Inject clocks and randomness.
- Bound work by input size or explicit fuel per logical step, and test exhaustion. Elapsed time, a sleep or a race winner never decides what is correct.
- Report cancelled work as incomplete, never as a rejection, and never cache it.

## Evidence

- Test observable behavior and invariants. Require identical bytes only where the contract does (wire format, digest, reproducible build).
- Say that a language form is supported only after Blaze compiled a minimal example in that edition.
- For a verification claim, name the checked representation and the trusted steps. Separate proved, compiler-derived, tested and unknown.
- For a known failure, name its owner and cause. Remove the entry when the test passes. For a bug in a real project, run that project's tests with Blaze.

## Focus a run

- Run [compiler commands](README.md#build-and-test) here. Repeat `-Dfilter` for the union of matches. Check the skip list.
- For test reuse, see [passed.zig](src/project/passed.zig). For session reuse, compare edits with fresh runs using `BLAZE_JOBS=4 zig test tools/session.zig` after `zig build user`.
- On Apple silicon, supply SDK headers as in [archive.yml](/.github/workflows/archive.yml). Run `zig libc > .zig-cache/libc.txt` once the cache directory exists, then `zig build user -j4 -Dtarget=aarch64-macos -Dversion=0.0.0 --libc "$PWD/.zig-cache/libc.txt"`.

- After codegen or kernel changes add `zig build test-bench`. After OS, install or release changes also test with `-Doptimize=fast`. For systems you cannot test, label the pull request `ci:windows`, `ci:macos`, `ci:linux` or `ci:all`.
- On a Mac run one heavy process per worker. Heavy tools wait for mains power and 24 GB of free memory. In a pipe, read the final FAIL line and the exit code. Low disk: `dev trim DIR 60`.
- Never work around a broken `~/.blaze/store` with a scratch HOME. Fix it.
- With several workers, one coordinator merges with `dev join`, shares one `dev round OUT` score per round, and runs `dev join-check LEDGER` before pushing. `dev claim --plan OUT/plan` shows free causes. Workers run `zig build check` and one filtered test, name the [switch](tools/dev/switches.txt), and never score everything.

## Trace a wrong result

- Start with the failing generic arguments. Find the first wrong value in the typed body, its instance, IR before and after optimization, then machine code.
- Test each primitive from two unrelated callers. Cross width, sign and overflow boundaries in [scalar tests](src/rust/code/native_test.zig).
- For stale results, vary one input at a time. Check the [facts callers use](src/codegen/fn_summary.zig) separately from the callee's body.

For macOS sample profiles use `blaze build --opt speed --profile-map MAP`, then `sample PID 10 -file REPORT` on the running sandboxed program. `dev profile MAP REPORT COUNTS` checks the image UUID and maps sampled PCs to functions. Use fresh paths and a complete report. `blaze build --opt speed --profile COUNTS` treats unseen functions as cold. Use a representative run.

For native optimisation evidence see [explanation v1](src/ir/explain.md). `dev explanation FILE...` reports unknowns by goal and pass.

## Score the front end

- Choose a [ladder rung](src/ladder/mod.zig). After changing a refusal, check the affected Rust UI directory with `--rung=reject`. Compare a crate's tests with rustc using `--rung=tests`.
- On a Mac, `dev fast ladder --score --rung=flow` compares the first 300 crates with the previous score. The fast build has no target for the run rung.
- Before starting a built ladder on a Mac, run `dev mains` and limit the ladder to four jobs. If interrupted, read `LEDGER.part/journal` for completed crates.
- Compare the score with actual checks and builds using `LEDGER=FILE dev commands OUT`.

## Measure work

- Save both streams of `zig-out/bin/blaze check DIR` cold, unchanged and after one edit. Alternate builds in both orders with fixed caches and workers.
- Profile a phase over five seconds cold or 100 ms warm. On a Mac use `sample PID 8`. If output ends but the process stays busy, sample cleanup and look for deferred work.
- Compare runs with `/usr/bin/time -l` on one core, then all cores. Report code and file sizes separately. `dev pkgbench` includes linking in `build_us_once` and leaves caches uncontrolled.

## Design hot code

Pay per item and pipeline: no barrier per crate, no heap allocation per node. Report instructions, cycles, peak memory and an unchanged answer count. Drop complexity that gains nothing. `dev pkgbench [--strict] PATH/TO/BLOOD/pkg [BLOOD_EXE BLAZE_EXE [NAME]]` compares kernels with Blood on Apple silicon: record both revisions and claim only the named workload.

1. Estimate cost from bytes divided by bandwidth and cycles per item. If far above that floor, change the algorithm first. Check shortcuts against the full algorithm on random input.
2. Compare 10 and 100 equal-sized items. Keep bytes hashed and outlined per item flat.
3. Cut memory traffic. Pack flags, separate cold fields and scan dense columns of small IDs. If misses dominate, batch eight lookups and prefetch the next batch.
4. Vectorize uniform loops and compare with a scalar implementation. Then split whole items across workers, heaviest first. Keep writes on separate cache lines and merge once. Count GPU transfer costs.

## Keep it simple

- Write new tools and checks in Zig, under `tools/dev/` or as build steps.
- Comment only why, invariants and traps. Machine output is stable, unwrapped and free of escapes.
- Remove dead and duplicate paths: `dev jank` finds clones and nested decisions, `dev reach` unimported files. Code is done when a real command uses it.
