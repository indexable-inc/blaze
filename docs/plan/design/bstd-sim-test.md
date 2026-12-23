---
status: plan
phase: partial
built: [packages/bstd/src/simtest.rs]
summary: Let tests supply simulated devices, replay a seed and keep an oracle across crashes.
date: 2026-11-12
---
# Simulation as the default test

## Today

See `packages/bstd/src/simtest.rs`.

The [test runner](../../../packages/bstd/src/simtest.rs) creates the simulated world.
Let a test supply a world with scripted peers or a withheld capability and still
use the same seed loop. Add full disks as a fault scoped to a directory.

## Replay

Pass the replay seed as a typed harness setting. Give the checker memory that
survives simulated power loss so its expected result is independent of the disk
being checked. Use this runner by default for Blaze edition tests.
