---
status: plan
phase: partial
built: [packages/core/src/wait.rs]
summary: "Choose waits from kernel facts and sample workers without interrupting their waits."
date: 2026-11-04
---
# Deadline waits and a signal-free sampler

## Today

See `packages/core/src/wait.rs`.

A sampling signal can interrupt a wait more often than its relative timeout. Retrying
the full timeout then leaves a worker asleep indefinitely. Keep the
[absolute deadline](../../../packages/core/src/wait.rs) across every retry.

## Choose the wait once

Use probed kernel facts to select the ring or direct calls before starting workers.
Check the absolute timer, registered wait region, futex and child wait operations
separately. Account for sandbox restrictions. If neither form works, name the
missing fact. Never try a different operation after an error.

## Linux sampling

The [sampler](../../../packages/bstd/src/telemetry/sampler.rs) uses a signal because
perf may be forbidden. To avoid disturbing workers even when a signal mask is absent,
use one task-clock event per worker with user call chains and context switches.
When perf is unavailable, report why sampling is off.

Count preemption as runnable time. Attribute a voluntary switch out to the active
span for the duration of the wait. Kernel stacks require more privilege than user
call chains, so leave a blocked sample without a stack.

Record the monotonic time, span, job and fiber on every context change in a bounded
per-thread ring. Match each delayed sample to the context in force at its timestamp.
Flight records alone cannot do this because they fold. Use the nearest still-open
ancestor for a closed span. Count samples older than the log as unattributed.
Check attribution across a fiber switch and a ring wrap.
