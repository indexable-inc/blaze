# One tape across simulators

## Today

[Sim](/packages/core/src/sim.bl) and the [scheduler](/packages/check/src/rng.bl)
draw from their own generators. Shrinking the [test tape](src/tape.bl)
cannot simplify those choices.

## Shrink the whole failure

Pass one tape through the test, simulator and scheduler. Label latencies, deliveries, torn
writes, failures and random or priority-based scheduling choices. Keep zero as the calm
choice and preserve the stream for existing seeds. A single case can then interleave
thread decisions with a disk crash and replay the smallest failing sequence it found.

For expensive prefixes, snapshot the world at a fork. Compare each branch with a full
replay from the start, including the choices drawn after the fork.
