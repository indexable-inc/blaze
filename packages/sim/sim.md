# One tape across simulators

## Today

[Sim](/packages/core/src/sim.bl) and the [scheduler](/packages/check/src/rng.bl)
draw from their own generators. Shrinking the [test tape](src/tape.bl)
cannot simplify those choices.

Use `failed.least.play(body)` to check a failure against its whole
recording. It checks each label and inclusive bound, even for trailing
zeroes, before delivering the answer. `at(n)` inspects the original
choice. A difference carries the index and both questions, with a missing
side at the end. Labels must distinguish operations that have the same
bound. A seed or `Tape::replay(values)` alone cannot check the questions.

For scripted answers, construct a `Record` of labelled choices and call
the same `play`. See the [wait tests](/packages/core/src/wait/tests.bl)
for a clock that also checks that an expired deadline needs no readings.
Keep stateful models when the point of the test is how a world responds
to a change in the program's actions.

## Shrink the whole failure

Pass one tape through the test, simulator and scheduler. Label latencies, deliveries, torn
writes, failures and random or priority-based scheduling choices. Keep zero as the calm
choice and preserve the stream for existing seeds. A single case can then interleave
thread decisions with a disk crash and replay the smallest failing sequence it found.

For expensive prefixes, snapshot the world at a fork. Compare each branch with a full
replay from the start, including the choices drawn after the fork.
