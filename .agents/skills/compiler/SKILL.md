---
name: compiler
description: Load when changing compiler semantics, lowering or cache keys, investigating stalls or measuring performance.
---

# Trace a wrong result

- Make the entry point instantiate the failing generic arguments. Compare inferred types
  in [type checking](../../../compiler/src/sema/typeck/) and the [selected call](../../../compiler/src/sema/lower/call.zig)
  before comparing pre- and post-optimization IR with emitted code.
- Exercise a new primitive with two unrelated callers. For arithmetic rewrites, test both
  sides of the width, sign or overflow boundary that makes the rewrite legal.
- Register correctness suites in [all_tests.zig](../../../compiler/src/all_tests.zig).
  Preserve the direct lowerer import for filtered discovery. Use [end-to-end tests](../../../compiler/src/e2e_tests.zig)
  for program status and output, [bench_tests.zig](../../../compiler/src/bench_tests.zig) for hardware thresholds.
- In the Rust front end, keep [Items and Source](../../../crates/blaze-surface/src/items.rs)
  queries independent of target emission, storage and the driver.

## Diagnose stale hits

Compare the inputs read on a miss with the key, varying each independently.
[Key.valId](../../../compiler/src/store/artifact_cache.zig) identifies a dependency bundle
regardless of compression or placement. [Config.key](../../../compiler/src/store/dep_fn_cache.zig)
adds function path, monomorphization, target and optimization tier.
When splicing, preserve record order because calls and pointers index records.
Keep borrows within the mapping lifetime. Change format identity for incompatible bytes.
See [shared records](../bstd/SKILL.md#shared-records) for reproducibility checks.

## Measure work

- Profile phases over five seconds or 100 ms warm. On Mac, run `sample <pid> 8` on the
  compiler itself. For hangs after output, capture cleanup too. Check for deferred
  compilation before treating idle workers and unchanged stacks as a stall.
- Compare `blaze build <path> -o <output> --stats` across cold, unchanged and single-edit runs.
  Save both streams. Compare `bzfn_hits`, `functions_lowered` and `functions_emitted`.
  Omit `--function-map` because it [disables a cache path](../../../compiler/src/cli/build_cmd.zig).
- Alternate revisions and reverse the order with worker count and cache state fixed.
  At fixed item size, compare 10 and 100 items. Require constant bytes hashed and
  outlined per item and a scaling exponent at most 1.15. Check it separately from
  the Rust curriculum's looser 1.35 threshold.

```sh
blaze run -q -p scripts --bin perfladder -- scale --stressor cfg-borrow --sizes 10,32,100
```

## Design hot code

1. Write the floor first: bytes touched / bandwidth, items × cycles. Compare with the measured
   cost. Far off means the design is wrong, not the loop.
2. Remove work: a cheaper question that refuses most candidates (the `Shape` filter in
   [match.zig](../../../compiler/src/rust/types/match.zig)), canonical forms, hash-consing, bit-set
   closure, e-graphs, union-find, automata. Prove or randomly test the shortcut against the slow form.
3. Shrink: ids of 32 bits or fewer, flags packed, cold fields in another column, arenas freed whole.
   Apple Silicon: 128-byte lines, 128 KiB L1D, 192 KiB L1I on performance cores.
4. Batch 8 independent lookups; prefetch the frontier. Then vectorise. Pays only when the
   sample shows cache misses or a long uniform loop.
5. Threads: whole items, heaviest first, no shared written line, results merged once.
   GPU or SME: large uniform batches only. Count the hand-off cost; most compiler work is branchy
   and stays on the CPU.
6. Measure both builds alternately on the same input, one thread, with `/usr/bin/time -l`:
   instructions, cycles, peak memory, same counts. Then at full width.
