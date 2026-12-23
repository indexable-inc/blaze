---
name: compiler
description: Compiler semantics, lowering, cache keys, stalls, ladder scores, performance measurement or the design of hot code.
---

# Trace a wrong result

- Instantiate the failing generic arguments at entry. Compare [typed bodies](../../../compiler/src/rust/body/) → [instances](../../../compiler/src/rust/mono/) → IR before and after optimization → emitted code. The first stage that differs has the bug.
- Test each primitive from two unrelated callers. Test both sides of width, sign and overflow boundaries for an arithmetic rewrite.
- Register correctness tests in [all_tests.zig](../../../compiler/src/all_tests.zig), scalar codegen in [native tests](../../../compiler/src/rust/code/native_test.zig), hardware thresholds in [bench_tests.zig](../../../compiler/src/bench_tests.zig).
- To run a function of the Blaze edition, put it in a library with `edition = "blaze-2026.11"` and print from a `main` with `edition = "2024"`. A Blaze `main` may not call `println!`, and the refusal names one effect at a time.
- Keep Rust [Items and Source](../../../crates/blaze-surface/src/items.rs) queries independent of emission, storage and driver.

## Score the front end

The ladder runs each stage (rung) over real crates and says what fails. A ledger holds one score. More flags: the header of [ladder/mod.zig](../../../compiler/src/ladder/mod.zig).

- Group the failures of one stage: `zig build ladder -- DIR --rung=R`.
- After an edit on a Mac: `dev fast ladder --score --rung=flow` scores the top 300 crates and compares with the last score. It serves every stage except code. For code score a shard: `--score --ranks=301-1000 --rung=code`.
- Full score: `blaze-ladder --score [--since=OLD] [--limit=300]`, at most `--jobs=4` on a Mac. `zig build ladder-score` puts it in `zig-out/bin`. It records crashes and limits (300 G instructions, 4 GB).
- Read a ledger: `--rows LEDGER TEXT`, `--compare OLD NEW`, `--plan LEDGER`, `--slow LEDGER`. After an interrupted score read `LEDGER.part/journal`.
- After a change to what a check refuses: `blaze-ladder ~/.blaze/ui/*/tests/ui/DIR --rung=reject`.
- Compare the crates' own tests, confined, with rustc's: `blaze-ladder --rung=tests [--only=heck,strsim|--ranks=A-B] [--since=LEDGER]`.
- Compare `blaze check` and `blaze build` with the score, cold, warm and after an edit: `LEDGER=F dev commands OUT [A-B]`.
- For many workers score once per [round](../landing/SKILL.md#coordinate-workers).

## Diagnose stale hits

Vary each input of the miss and compare with the key. [Key.valId](../../../compiler/src/store/artifact_cache.zig) identifies a dependency bundle across compression and placement. [Config.key](../../../compiler/src/codegen/dep_fn_cache.zig) adds function path, monomorphization, target and optimization tier.
Splice standalone packs in record order. Native callers retain module IDs hashed in optimized SSA. Rebind BL sites in the final copy. Keep borrows within the lifetime of the mapping. Change the format identity when bytes become incompatible. See [shared records](../bstd/SKILL.md#shared-records).

For native Arm edits run `BLAZE_TIMES=1 zig-out/bin/blaze build FILE --opt build -o OUT` after changing a constant in a non-inlined callee. Read `native hits` (machine code only). Identical inputs may skip emission altogether. Check caller reuse and invalidation with `zig build test -Dfilter=BZFN -Dfilter=fn_summary -Dfilter='native leaves'`.

## Measure work

- Native Rust `build`, `run` and `test` accept `--opt build` (default), `--opt speed` (optimize the module and loops) or `--opt size` (inline tiny marked leaves and omit local names). Check equal answers before comparing cycles. Report text and file bytes separately.
- [dev pkgbench](../../../AGENTS.md#fast) prints `exe_bytes` and `build_us_once` per side. The latter includes linking with uncontrolled caches. Repeat with fixed caches to compare compile times.
- Profile a phase that takes over 5 s, or over 100 ms warm. On a Mac run `sample <pid> 8` on the compiler, through cleanup when it hangs after its output. Look for deferred compilation before you call it a stall.
- Save both streams of `zig-out/bin/blaze check DIR` cold, unchanged and after one edit. Alternate the two builds in both orders, with fixed workers and cache state.
- At a fixed item size compare 10 and 100 items. Require constant bytes hashed and outlined per item, and a scaling exponent of at most 1.15. The Rust curriculum alone allows 1.35.

```sh
blaze run -q -p scripts --bin perfladder -- scale --stressor cfg-borrow --sizes 10,32,100
```

## Design hot code

Try in this order: a better algorithm, less memory, dense L1 columns with small IDs and no pointer chasing, batching and prefetch, SIMD, then parallelism or GPU. [What to report](../../../AGENTS.md#fast).

1. Estimate bytes / bandwidth and items × cycles. Redesign if the measured cost is far above that floor.
2. Reject candidates early, like [Shape](../../../compiler/src/rust/types/match.zig). Prove a shortcut, or compare it with the slow path on random input.
3. Use IDs of at most 32 bits, packed flags and separate cold columns. Free arenas whole. Apple performance cores have 128-byte lines, 128 KiB L1D and 192 KiB L1I.
4. For measured cache misses batch eight lookups and prefetch the frontier. Vectorize long uniform loops.
5. Schedule whole items, heaviest first. Never share a cache line that is written. Merge once. Use GPU or SME only for large uniform batches, and count the handoff.
6. Measure NEON/AVX, SME, CRC/AES, unified GPU and OS paths against a scalar oracle.
7. Compare both builds on identical input with `/usr/bin/time -l`, one thread, then full width.
