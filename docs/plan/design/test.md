---
status: plan
summary: "Share test builds and replay property failures while detecting changes to the test itself."
date: 2026-11-16
phase: partial
built: [packages/sim]
---
# Tests

## Today

See `packages/sim`.

Use the [simulation library](../../../packages/sim/src/lib.rs) to drive
property tests in the runner. Keep the result tied to the exact source,
inputs and cases exercised.

## Shared compilation

Give an item its identity before filtering by test configuration. Share
a result between normal and test builds only if each answer it read stays
the same, including absent names, enabled features and macro expansions.
A new test-only sibling must leave unrelated item identities alone.

## Property tests

Allow typed arguments on a test. Draw fields in declaration order and
variants in index order. Require an explicit generator for private fields
or invariants the runner cannot infer. Name the field when no valid draw
is available.

Give the parent the tape as the child makes choices so a panic preserves
the failing case. Divide seed ranges across workers and commit results in
case order. Replay the smallest failure in a fresh child. A different result
signals dependence on earlier cases and rules out reuse.

Replay outstanding failures before new cases. When a failure starts
passing, retain the tape as a regression. Keep up to 64 per test and
announce eviction. Include the seed range, case count and regression tape
digest in the key. Background search may find a failure but cannot turn an
incomplete run into a pass.

## Differential and end-to-end tests

Compare a pure function with its last successful version over the same
inputs. Reject changes to input or output type identity before calling
either version. Include normalization and approvals in the comparison key.

Track reads and calls across spawned workspace programs. A child that
cannot be traced makes the result ineligible for reuse. Treat snapshots
as inputs and refuse writes to them during the test. On cancellation
report the blocked step, resource, child and recent output.

## Changes to the check

Flag a change that edits both code reached by a test and the criterion
that accepted it. Identify a deleted or ignored test, changed expected
panic, lower budget, edited snapshot, changed approval or normalization,
or removed failure tape. Ask for the reason. Report edits to the test
body separately because ordinary refactoring often moves both bodies.
