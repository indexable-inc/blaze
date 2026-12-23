---
status: plan
summary: "Schedule individual compiler items without blocking a worker on another item or repeating work."
date: 2026-11-17
phase: partial
built: [packages/core/src/claim_table.rs, packages/bstd/src/task/threads.rs]
---
# Parallel checks

## Today

See `packages/core/src/claim_table.rs` and `packages/bstd/src/task/threads.rs`.

The packages have [claims](../../../packages/core/src/claim_table.rs) and a
[worker pool](../../../packages/bstd/src/task/threads.rs). The goal for the native
compiler is one entry per item even when another worker holds a fact it needs.

## End state

Ask for dependencies visible in the text before starting a signature, body or instance.
For a dependency discovered during inference, compute it inline if free. Otherwise
park the item with its inference state and resume at the question when the owner
publishes. Parking a fiber would keep an entire stack for each pending question.

Group a cycle of module scopes into one job. Report any other cycle with the items
that form it. A deadline can identify a stuck job but cannot decide the answer.

Keep shared inputs immutable. Intern locally and number entries by first use within
each record. Send workers batches from one file and let them prepare their own jobs.
Keep individual keys, results and failures. Compare record bytes and ordered findings
with one worker, many workers and reversed completion.

A job that exhausts its frame should report `FrameFull` with the task, frame, bytes
requested, peak and reserve. Let unrelated work finish. Require a proof that the
allocator never refuses before permitting infallible growth. A frame cannot supply it.
Measure per-item peaks and process footprint separately.
