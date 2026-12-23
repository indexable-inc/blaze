---
status: plan
phase: partial
built: [compiler/src/rust/mono/effects/mod.zig]
summary: "Track lock order, blocking waits and synchronization along request paths."
date: 2026-11-13
---
# Lock and synchronization effects

## Today

See `compiler/src/rust/mono/effects/mod.zig`.

Extend the [instance summary](../../../compiler/src/rust/mono/effects/mod.zig)
with lock acquisitions and durable writes. A blocking call can stall an entire
event loop. A sync on the path to a response makes every client wait for disk.

## Lock classes

Follow receivers through moves, borrows and dereferences. Identify a class by
the declaring type and field, static path, local lock name or, when nothing more
is known, the lock type. Carry a returned guard's class through an accessor.

Per instance, `Locks` holds three sets:
- `taken`: the classes taken, each with its fewest-calls witness.
- `order`: the edges "holds A while taking B", its own and its callees'.
- `across`: a guard held across a call that blocks. A call the guard is passed to (a condvar's
  `wait`) is not counted, because that call releases the guard. A call of a foreign function
  whose row has `Block` (`read`, `fsync`) counts too, unless it is trusted `nonblocking`. Such
  a call is not a site of the walk, so the walk keeps its own list of them for this pass.

Each set is sorted and capped at 32 entries. A summary past the cap, or one reaching a body
that does not lower, is `wide`: unknown, never taken as clean. The lock lints report only what
they can show (a cycle with both chains, a guard across a named call); a wide summary is
refused only at a function that asked (`#[blaze::lock_checked]` on it or `#![..]` on a module
around it, or a role attribute), and is silent elsewhere: most code reaches a body that does
not lower. An edge from a class to itself (two locks of one coarse class, or a re-take) is not
added: it would make every such class a cycle.

## Checks

- **`blaze::loop_turn_effects`**: `#[blaze::bounded_turn]` refuses `Block`, `Io`, `Sync`,
  `Lock`, `Unchecked` and `ForeignUnknown` through every callee. The allow-list of uncontended,
  loop-owned locks is a trusted annotation: `#[blaze::bounded_turn(trusted = "why")]` on the
  accessor that takes such a lock. It is per function because a lock's class is not a name a list can hold across
  crates.
- **`blaze::sync_on_answer_path`**: `#[blaze::answers_request]` refuses `Sync`, `Unchecked`
  and `ForeignUnknown`.
- **`blaze::lock_order`**: the crate's graph of `order` edges, over the summaries of its
  non-generic functions (callees' edges included, so an order fixed in a dependency counts). A
  cycle is one finding at the function whose own body adds an edge of it, printing both
  chains: where A is held while B is taken, and the reverse.
- **`blaze::lock_across_wait`**: a guard of class A live across a call that has `Block`
  (thread-blocking, the gap between `held_across_wait`, which covers fiber parks, and
  `lock_held_across_slow`, which covers IO and allocation). The finding names the guard's
  class, the call and the call's block witness.
