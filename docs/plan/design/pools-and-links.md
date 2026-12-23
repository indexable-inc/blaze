---
status: plan
summary: "Graphs, trees with parents and caches: one Pool owns the nodes and a link is an Id that the pool opens. A dead id is an error and never another node."
date: 2026-12-23
phase: partial
built: [crates/blaze-pool/src/lib.rs, crates/blaze-ecs/src/id.rs]
---
# Pools and links

Use a pool when nodes need links that survive moves and reject a removed target.
Here a leaf can reach its parent. Detaching the leaf lets the next collection free it.

```rust
use bstd::pool::{Id, Pool};

struct Node { parent: Option<Id<Node>>, child: Option<Id<Node>> }

let mut tree = Pool::new(alloc)?;
let root = tree.add(Node { parent: None, child: None })?;
let leaf = tree.add(Node { parent: Some(root), child: None })?;
tree[root].child = Some(leaf);
assert_eq!(tree[leaf].parent, Some(root));

tree[root].child = None;
let freed = tree.keep([root], |node, link| {
    if let Some(id) = node.parent { link(id); }
    if let Some(id) = node.child { link(id); }
})?;
assert_eq!(freed, 1);
assert!(tree.get(leaf).is_none());
```

## Today

[Pool](../../../crates/blaze-pool/src/lib.rs) owns its nodes in one growable block.
The caller supplies the allocator. An `Id<T>` can be copied and sent without sending the node.
Every lookup checks the whole id and whether the slot is occupied.

- `pool[id]` stops at the access with “dead id or id from another pool”. Slots store no removal location.
  `get`, `get_mut` and `remove` return `None` in either case. A successful `remove` returns the node.
- `two(a, b)` lends both nodes mutably in argument order if both are live and distinct.
- `len()` counts live nodes. `iter()` yields each id and node in insertion order. Reusing a slot puts the new node last.
- `keep(roots, links)` follows only the links the caller reports, ignoring dead and foreign ids.
  It visits each reachable node once, then removes the rest, including unreachable cycles, and returns the count removed.
  It borrows four bytes of scratch space per slot from the allocator. Allocation failure leaves the pool unchanged.
  Dropping the pool frees all remaining nodes.

[Entity](../../../crates/blaze-ecs/src/id.rs) shares packing, unpacking and generation retirement.
Its public raw format gives 32 bits each to slot and generation and reserves zero for null.
Using pool ids directly would require changing that format and the stable ids of built-in entities.

## What keeps an old link dead

The [boundary tests](../../../crates/blaze-pool/src/tests.rs) cover each field, from low to high.

- **32 slot bits.** All ones ends a list. With 4,294,967,295 slots and none reusable, `add` returns
  `SlotsFull`. Memory or address space can run out earlier, reported as `Allocation`.
- **12 generation bits.** A slot starts at zero. Removing generation 4,095 retires the slot forever.
  A later addition needs another slot.
- **20 pool bits.** Pool numbers start at one, so zero is available for `None`.
  Both `Id<T>` and `Option<Id<T>>` occupy eight bytes. Independent heaps share a process-wide counter
  so they cannot issue the same number. Dropping a pool never returns its number.
  After 1,048,575 pools, `Pool::new` returns `PoolsFull` for the rest of the process.

## What the optimizer gets

The goal is to reuse a successful check until a call can remove the node.
[Views](edition.md) could identify those calls. Elimination of repeated checks remains unverified.
