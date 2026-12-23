# Native compiler

Build with `zig build` here (Zig 0.17.1) to get `zig-out/bin/blaze`. To find where to fix something, [look up the symptom](README.md#where-to-change-things). A test for an incremental bug includes the edit and checks what is rebuilt. Before submitting run `zig build quick`.

## Focus a run

- Run [compiler commands](README.md#build-and-test) here. Repeat `-Dfilter` for the union of matches. Check the skip list.
- For test reuse, see [passed.zig](src/project/passed.zig). For session reuse, compare edits with fresh runs using `BLAZE_JOBS=4 zig test tools/session.zig` after `zig build user`.
- On Apple silicon, supply SDK headers as in [archive.yml](../.github/workflows/archive.yml). Run `zig libc > .zig-cache/libc.txt` once the cache directory exists, then `zig build user -j4 -Dtarget=aarch64-macos -Dversion=0.0.0 --libc "$PWD/.zig-cache/libc.txt"`.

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

1. Estimate cost from bytes divided by bandwidth and cycles per item. If far above that floor, change the algorithm first. Check shortcuts against the full algorithm on random input.
2. Compare 10 and 100 equal-sized items. Keep bytes hashed and outlined per item flat.
3. Cut memory traffic. Pack flags, separate cold fields and scan dense columns of small IDs. If misses dominate, batch eight lookups and prefetch the next batch.
4. Vectorize uniform loops and compare with a scalar implementation. Then split whole items across workers, heaviest first. Keep writes on separate cache lines and merge once. Count GPU transfer costs.
