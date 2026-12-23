---
status: plan
date: 2026-12-23
phase: unstarted
summary: Compare the tokens spent solving a task and the cost of running the resulting program.
---
# The scoreboard

Choose about 50 real tasks. For each, keep the prompt, a correctness test, the shortest
known passing Blaze program and the fastest known implementation.

Count every token the model reads or writes until the test passes, including errors and
retries. Run its answer and both reference programs on the same input. Compare time and
peak memory at the same answer count.

Many retries suggest a missing call or an error without a fix. A short program far behind
the fastest suggests a lost fact or a missing rewrite. Keep a change when it improves one
of [the two measures](../philosophy.md#the-goal) without making the other worse.
