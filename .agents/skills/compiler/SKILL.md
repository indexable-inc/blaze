---
name: compiler
description: Load when changing compiler semantics, lowering or cache keys, investigating stalls or measuring performance.
---

# Trace a wrong result

- Make the entry point instantiate the failing generic arguments. Compare inferred types
  in [typed bodies](../../../compiler/src/rust/body/) and [instances](../../../compiler/src/rust/mono/)
  before comparing pre- and post-optimization IR with emitted code.
- Exercise a new primitive with two unrelated callers. For arithmetic rewrites, test both
  sides of the width, sign or overflow boundary that makes the rewrite legal.
- Register correctness suites in [all_tests.zig](../../../compiler/src/all_tests.zig).
  Use [native tests](../../../compiler/src/rust/code/native_test.zig) for scalar code generation,
  [bench_tests.zig](../../../compiler/src/bench_tests.zig) for hardware thresholds.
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
- Compare `zig-out/bin/blaze check DIR` across cold, unchanged and single-edit runs. Save both streams.
- Alternate revisions and reverse the order with worker count and cache state fixed.
  At fixed item size, compare 10 and 100 items. Require constant bytes hashed and
  outlined per item and a scaling exponent at most 1.15. Check it separately from
  the Rust curriculum's looser 1.35 threshold.

```sh
blaze run -q -p scripts --bin perfladder -- scale --stressor cfg-borrow --sizes 10,32,100
```
