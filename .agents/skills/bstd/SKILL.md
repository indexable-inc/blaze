---
name: bstd
description: Load when changing Rust drivers, memory ownership, input validation, shared records or simulation tests.
---

# Drivers and waits

- In [blaze-core](../../../crates/blaze-core/src/lib.rs), advance each durability `Effect`
  on its `Completion`. Carry unfinished publication and cleanup through error exits.
- Charge retries and nested searches to one budget. A blocked task needs a pending
  operation with an owner or a future deadline. Otherwise report a stall.
- Keep one absolute [Deadline](../../../crates/blaze-core/src/wait.rs) across interruptions
  and spurious wakes. Distinguish timeout from clock failure. Drop thread-local borrows
  and guards before suspending because a fiber may resume on another thread.
- Record direct macOS libSystem imports and reasons in the [ratchet](../../../tools/ratchets/blaze-sys-libsystem.txt).
  Omit dynamically resolved symbols and test that required private symbols resolve.

## Ownership and input

- [cap::Vec](../../../crates/blaze-own/src/cap.rs) stores no allocator. Keep the growth
  allocator alive through element destruction on every exit, including `?`.
  Use `BrandedAlloc::scope` with `BrandedVec` across helpers. Check bounds separately.
- [RelPath::parse](../../../crates/blaze-std/src/safety.rs) checks spelling only.
  Prevent symlink traversal in the extraction driver. For URLs, transport `as_str()`
  because display redacts fields. Escape separately for markup.
- Pass the minimum encoded element size to [WireSlice::checked_reserve_count](../../../crates/blaze-std/src/safety/wire.rs)
  before growing a destination. Bound recursive decoding with `Depth<MAX>`.

## Shared records

Bind bytes and summary to one verified handle. Store root-relative paths and item-relative
`RelSpan` values until diagnostic rendering. Merge parallel results in input order and
sort unordered entries. Compare fresh and restored bytes across different checkout roots.

## Simulation tests

Drive production effects with [Sim](../../../crates/blaze-core/src/sim.rs). In [blaze-sim](../../../crates/blaze-sim/),
derive schedule, time and faults from the replay tape. Use tiny capacities to force rollover.
Check invariants after each step and after recovery with unsynced writes lost.

| Inject | Require |
| --- | --- |
| Short write, failed sync or full disk | Readers see no partial batch. |
| Crash around rename or directory sync | Every file named by the recovered manifest exists and is intact. |
| Crash between commit and cursor advance | Each input is accounted for exactly once. |
| Deletion while a reader holds a pin | All protected files survive. |
| Switch at each atomic operation | No update disappears. Test persistence separately. |

Remove one safeguard in a test control and require a counterexample within the case budget.
Replay the reported `BLAZE_SIM_TAPE` and save the minimized case as a regression.

For a Linux kernel wait, follow [filtered.rs](../../../crates/blaze-core/src/wait/filtered.rs).
Register cases with `take_over` and bound each child with `run`. Fail on `Ended::Hung`.
The marked child must finish under the sandbox filter. The unmarked control must fail naming `io_uring_setup`.
