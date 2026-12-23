---
name: compiler
description: Compiler semantics, lowering, cache keys, stalls or performance measurement.
---

# Trace a wrong result

- Instantiate the failing generic arguments at entry. Compare [typed bodies](../../../compiler/src/rust/body/) → [instances](../../../compiler/src/rust/mono/) → IR before and after optimization → emitted code.
- Two unrelated callers per primitive. Test both sides of width, sign and overflow boundaries for arithmetic rewrites.
- Register correctness in [all_tests.zig](../../../compiler/src/all_tests.zig), scalar codegen in [native tests](../../../compiler/src/rust/code/native_test.zig), hardware thresholds in [bench_tests.zig](../../../compiler/src/bench_tests.zig).
- Keep Rust [Items and Source](../../../crates/blaze-surface/src/items.rs) queries independent of emission, storage and driver.

## Diagnose stale hits

Vary each miss input against the key. [Key.valId](../../../compiler/src/store/artifact_cache.zig) identifies a dependency bundle across compression and placement. [Config.key](../../../compiler/src/codegen/dep_fn_cache.zig) adds function path, monomorphization, target and optimization tier.
Splice in record order (call and pointer indices). Keep borrows within mapping lifetime. Change format identity for incompatible bytes. Check [shared records](../bstd/SKILL.md#shared-records).

## Measure work

- Profile phases over 5 s or 100 ms warm. Mac `sample <pid> 8` on compiler, including cleanup for hangs after output. Check deferred compilation before diagnosing stalls.
- Save both streams of `zig-out/bin/blaze check DIR` cold, unchanged and after one edit. Alternate builds in both orders with fixed workers and cache state.
- At fixed item size compare 10 and 100 items. Require constant bytes hashed and outlined per item and scaling exponent ≤1.15. Rust curriculum separately allows 1.35.

```sh
blaze run -q -p scripts --bin perfladder -- scale --stressor cfg-borrow --sizes 10,32,100
```

## Design hot code

Follow [optimization order and reporting](../../../AGENTS.md#fast).

1. Estimate bytes / bandwidth and items × cycles. Redesign if measured cost far exceeds that floor.
2. Reject candidates early like [Shape](../../../compiler/src/rust/types/match.zig). Prove shortcuts or randomly compare with the slow path.
3. IDs ≤32 bits, packed flags, separate cold columns, free arenas whole. Apple performance cores have 128-byte lines, 128 KiB L1D and 192 KiB L1I.
4. For measured cache misses batch eight lookups and prefetch the frontier. Vectorize long uniform loops.
5. Schedule whole items heaviest first. No shared written cache line. Merge once. Include handoff cost for GPU or SME on large uniform batches only.
6. Compare both builds on identical input with `/usr/bin/time -l`, one thread then full width.
