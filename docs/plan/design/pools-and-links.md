---
status: plan
summary: "Reuse a node lookup while the caller can show the node stays live."
date: 2026-12-23
phase: partial
built: [packages/pool/src/lib.rs, packages/ecs/src/id.rs]
---
# Reuse a checked link

## Today

See `packages/pool/src/lib.rs` and `packages/ecs/src/id.rs`.

A [pool](../../../packages/pool/src/lib.rs) checks a link on every lookup. The
[entity format](../../../packages/ecs/src/id.rs) must keep its stable built-in ids.
It uses the whole high word for a generation, so changing it to a pool id would break stored links.

## When a second check can go

Use the views a call takes to show whether it can remove a node. Reuse a successful
check of the same id in the same pool until removal becomes possible. Compare emitted
code across a read and across removal followed by reuse of the slot. The latter must
still reject the old id.
