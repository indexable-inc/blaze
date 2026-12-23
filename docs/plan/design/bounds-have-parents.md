---
status: plan
phase: partial
built: [packages/mem/src/bound.rs]
summary: Charge concurrent tasks and growing arenas to a shared parent budget.
date: 2026-11-27
---
# Bounds have parents

## Today

See `packages/mem/src/bound.rs`.

[Child frames](../../../packages/mem/src/bound.rs) take fixed shares. A spawned task
should take a share of its spawner's frame too, so siblings together cannot reserve
more than the parent. Raise a parent's bound explicitly if its children cannot fit.

## Concurrent grants

A worker cannot borrow a task frame across threads. Share the budget separately and
reserve with compare-and-swap. Check all interleavings against a model and require
it to catch a deliberately split load and store.

To let an arena grow while siblings are idle, update its carved size and remaining
budget in one atomic operation. On refusal, report the allocator, bound, use and
request even at infallible allocation sites.
