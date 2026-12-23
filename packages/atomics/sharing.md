# Which thread owns the bytes?

The [speed table](/compiler/design/fastest-from-safe.md) assigned sharing to
the language and borrowed counts to the optimizer. Both examples can be
expressed by a package. An explicit reference count can be observed, including
through destruction. A task can instead carry a loan through its join.

## Inventory

On the joined base, `rg -ow UnsafeCell packages` had 172 matches in 44 files,
including comments and tests. Restricting it to `-g '*.bl'` gave 168 in 42.
A text search alone misses algorithms already using atomic storage.

| Sharing pattern | What guards access | Examples under packages |
|---|---|---|
| One writer, many readers | Publish the initialized prefix. Never overwrite a published entry while readers can hold it. | trace/src/capture.bl, one lane per writer |
| Sequence lock | Copy atomic fields, validate the version, then interpret. | runtime/src/task/seat.bl, trace/src/ring.bl, mem/src/racy.bl |
| Epochs | Unlink before retirement. Keep the allocation through every earlier reader's grace period. | reclaim/src/lib.bl and its model, mem/src/revision.bl for arena reuse |
| One producer, one consumer | Each side advances its own cursor. Device rings also need platform guarantees. | sys/src/linux/xdp.bl, hw/src/fast.bl |
| Many producers or consumers | Claim positions and publish individual slots. A single sender or receiver can use the same protocol. | queue/src/array.bl and seg.bl, runtime/src/sync/chan.bl and rt.bl |
| Per-worker counters | Separate writers by worker identity, exclude reentry and fold after joining. Concurrent sampling needs atomic fields. | runtime/src/task/per_worker.bl, runtime/src/workers.bl, sys/src/sample.bl |
| Once | Publish immutable data. Waiting for a fallible initializer also needs rollback. | trace/src/record.bl, atomics/src/lib.bl, own/src/spin.bl, swiss/src/sync.bl, foldhash/src/seed.bl |
| Handoff | One winner moves the value. Reuse must also order the move before the next write. | runtime/src/rt.bl, runtime/src/task/threads.bl, core/src/uring.bl |
| Work stealing | One owner pops and multiple thieves compete for the last item. | work-queue/src/deque.bl |

Other hits include locks (lock, hash, format-core, own, swiss), device and
guest buffers (core, sys, runtime), local arenas and permission tokens (own),
test doubles (silicon), the checker's tracked memory and type metadata
(reach, freeze, memo-map, solve, text). One primitive cannot replace all of
these. For example, atomically moving a pointer gives no grace period.

## Choosing a protocol

- `PublishOnce<T>` lends the same value to all readers. A racing setter gets its
  input back. No initializer waits. The winning claim has no predecessor's
  payload to acquire.
- `Slot<T>` moves ownership, including a Send value that cannot be shared by
  reference. Both directions publish. A failed put returns the input.
- `Snapshot<N>` replaces an array as a unit. A read returns a complete array
  or nothing. Every overlapping access is a relaxed atomic byte access. An
  acquire of the even version excludes older bytes. Seeing a newer byte
  connects the writer's release fence to the reader's acquire fence, so
  validation cannot still see the old version. Never reuse a version. A
  racing plain copy, even a discarded or volatile one, has no such meaning.
  Keep storage live and initialized. Decode only after validation.
- A scoped task taking `&T` needs no count on T. The closure outlives the
  handle's loan, or the batch's loan for stored handles. This relies on linear
  completion and joining during unwind. It says nothing about the counts
  protecting the worker pool, wakeups or other scheduler state.

## Evidence and limits

The weak-memory tests in [tests.bl](src/tests.bl) select `blaze_check` because
it models coherent choices of earlier stores, fences and conflicting plain
accesses. The simulator's formal DPOR explores schedules over explicit
transitions. Here the checker drives the implementation itself. The tests
remove the preemption bound and disable random sampling and replay.
The checker still bounds branches and excludes reads from future stores.
These are small litmus tests, not proofs for arbitrary executions.

Source comparison against the local implementations, counting operations on
the successful path, excluding setup and teardown:

| Operation | Before | After |
|---|---|---|
| Trace install | acquire CAS, release store | relaxed CAS, release store |
| Trace lookup | acquire load, inspect optional payload | acquire load, read initialized payload |
| Runtime put or take | acquire CAS, release store | acquire CAS, release store |

The two former implementations contained eight unsafe blocks or impls
combined. Their callers now use safe methods. The new slot contains four
unsafe blocks or impls. These counts measure source, not latency or machine
instructions. The compiler fixture checks overlapping immutable input loans
separately from scheduling.
