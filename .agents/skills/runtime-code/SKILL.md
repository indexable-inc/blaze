---
name: runtime-code
description: Load when changing Rust runtime drivers, scheduling, blocking waits or crash recovery.
---

# Rust runtime code

## Separate decisions from execution

- Feed observations, received bytes and time into a synchronous state machine.
  Keep ordering, deadlines, leases and retry decisions there.
  Let the driver perform requested operations and return their outcomes.
- In [blaze-core](../../../crates/blaze-core/src/lib.rs), represent each write, sync,
  rename, deletion and lock as an `Effect`. Advance on its `Completion`.
  Carry unfinished publication or cleanup in the state through every error exit.
- Drive the production state machine with [`Sim`](../../../crates/blaze-core/src/sim.rs).
  Interrupt each durability step and check recovery after losing unsynced writes.
  See [testing](../testing/SKILL.md) for test selection.

## Bound work and waits

- Charge nested searches and retries to a shared step budget.
  On exhaustion, return a typed error naming the goal and progress.
  Cache a negative answer only after the entire search completes.
- If a task cannot advance, identify its pending operation and owner.
  Report a stall if it has neither pending work nor a future deadline.
- Use [`blaze_core::wait`](../../../crates/blaze-core/src/wait.rs) with one absolute
  `Deadline`. Recompute remaining time after interruptions and spurious wakes.
  Handle `Waited::Ready`, `Waited::Deadline` and clock failure separately.
- A fiber can resume on another thread. Release thread-local borrows, lock guards
  and thread-bound values before suspending.

## Driver boundaries

- Add typed kernel operations and raw kernel layouts in `crates/blaze-sys/`.
  Keep higher-level framework bindings in the host driver.
- Record direct macOS `libSystem` imports and their reasons in
  [the import list](../../../tools/ratchets/blaze-sys-libsystem.txt).
  Omit dynamically resolved symbols. Test that required private symbols resolve.
- Preserve the original error and attach the operation, path or job that failed.
  Never substitute a default result after a failed operation.
