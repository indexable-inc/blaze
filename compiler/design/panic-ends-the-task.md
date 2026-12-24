# A panic ends the task

In Rust any call can panic, and a caller further up can catch it and go on. So data may be left half changed, and each careful
function has to ask what happens if it stops here. Models do not ask. They also cannot see it, since nothing at the call says so.

## The rule

- A panic ends the task: the thread, the actor or the `task(..)` scope that runs the code. Nothing inside it goes on.
- What only the task owned is dropped. No other code can have seen it.
- **A failure goes to the owner of what was damaged.** If the task held a lock on shared data, that data may be half changed, so
  the scope that owns the lock fails too. There is no poisoned lock to unwrap and none to ignore.
- Whoever started the task gets the failure as a value, with message and place, and decides: start it again, or fail as well.
- `catch_unwind` is not in the edition. To survive a failure, run the work as a task. That also names what it may damage.
- A failure that a caller can do something about is a `Result`. A panic is a bug.

## Destructors

They run while the task ends, the last value first, and see only values that were whole when they were passed or stored. A destructor
that panics ends the process. A linear value, such as an open transaction, is abandoned by its `drop_with` form and never committed.

## With Rust crates

A crate of a Rust edition keeps its meaning, `catch_unwind` too, for panics of its own code. A panic in Blaze code that a Rust crate
called passes by its `catch_unwind` and ends the task. Else that crate could go on with data that Blaze code left half changed.

## What the optimizer gets

The owner gets the first panic in program order, with its message and place, and all output before it stands. So
checks are joined only where nothing is lost by it: `ir/opt/checked.zig` runs four turns of a loop that write nothing,
asks once whether one of them would have stopped, and if so runs them again as they are written.

Writes to memory that only the task can reach need no order before a check that can panic. So a bounds check in a loop no longer
stops the loop from being vectorized, and checks can be joined in front of it. Writes that another task or the outside can see keep
their order.

## Order

1. Task scopes with the failure as a value, on the existing actors.
2. Refuse `catch_unwind` in the edition, and pass by it from Blaze code.
3. Locks that fail their owner.
4. The freedom in the optimizer, with a test on a loop that has a bounds check and a write.
