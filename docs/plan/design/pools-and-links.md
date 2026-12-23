---
status: plan
summary: "Graphs, trees with parents and caches: one Pool owns the nodes and a link is an Id that the pool opens. A dead id is an error and never another node."
date: 2026-12-23
phase: unstarted
---
# Pools and links

```rust
struct Node { name: String, parent: Option<Id<Node>>, children: Vec<Id<Node>> }

let mut tree = Pool::new();
let root = tree.add(Node { name: "root", parent: None, children: [] });
let leaf = tree.add(Node { name: "leaf", parent: root, children: [] });
tree[root].children.push(leaf);
tree.remove(leaf);
tree[leaf]            // stops: `leaf` was removed at tree.rs:14
tree.get(leaf)        // None
```

Data that points at itself has no single owner for each part, so ownership of nodes cannot express it. Models then use plain numbers,
`nodes[17]`. A number outlives its node, and after a removal it opens another one without an error.

## The rule

- The pool owns all nodes. A link is an `Id<T>`: a slot and the generation of its node. It can be copied, stored and sent.
- `pool[id]` gives the node or stops with a message. `pool.get(id)` gives an `Option`. No operation gives another node: a slot whose
  generations are used up is not used again.
- `pool.two(a, b)` lends two nodes for change at once and refuses `a == b`.
- Order of iteration is the order of adding, so that a run repeats.
- Cycles die with the pool. `pool.keep(roots)` removes what cannot be reached from `roots`. It runs when it is called, never by itself.
- An entity of the ECS is the same `Id`. There is one mechanism, not two.

## Not solved by the type

Two pools of the same node type give ids of the same type. The pool also checks where an id comes from: each pool takes a number from
the allocator that it was made with, and the id carries it. A wrong pool is a stop with a message, like a dead id.

## What the optimizer gets

A pool is one block of memory, so nodes stay close together. Between two calls that may remove a node, an id that was checked
once is known to be good, and the check in a loop goes away. Views ([edition](edition.md)) tell which calls may remove.
