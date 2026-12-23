---
status: plan
phase: partial
built: [packages/sim, packages/core/src/sim.rs, packages/check/src/rng.rs]
summary: "Shrink disk failures and thread schedules together on one replayable tape."
date: 2026-11-13
---
# One tape across simulators

## Today

See `packages/sim` and `packages/core/src/sim.rs` and `packages/check/src/rng.rs`.

[Sim](../../../packages/core/src/sim.rs) and the [scheduler](../../../packages/check/src/rng.rs)
draw from their own generators. Shrinking the [test tape](../../../packages/sim/src/tape.rs)
cannot simplify those choices.

## Shrink the whole failure

Pass one tape through the test, simulator and scheduler. Label latencies, deliveries, torn
writes, failures and random or priority-based scheduling choices. Keep zero as the calm
choice and preserve the stream for existing seeds. A single case can then interleave
thread decisions with a disk crash and replay the smallest failing sequence it found.

For expensive prefixes, snapshot the world at a fork. Compare each branch with a full
replay from the start, including the choices drawn after the fork.
