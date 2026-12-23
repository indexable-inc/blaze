---
status: plan
summary: "Decisions for the package split on capabilities, waiting, completion and checks for hidden costs."
date: 2026-11-10
phase: partial
built: [packages/bstd]
---
# Standard library decisions

## Today

See `packages/bstd`.

As [packages](packages.md) replace bstd, keep these guarantees across
package boundaries. A call should say which resources it needs and when
it can wait, copy input or commit a change to disk.

## The blaze edition: opting in

The edition supplies the prelude. A Rust caller must be able to use the
same package implementation through a [migration adapter](std-bstd-bridge.md).
Moving a package must never change what a Rust edition program can observe.

## Capabilities

Grant each resource separately at entry. Refuse a missing required grant
before starting work and name every missing grant together. A directory
can yield a narrower directory, a clock cannot grant a timer, and a
read-only handle cannot regain write access.

## Decided

Defer revocation. A borrowed grant has a lifetime that the caller can
reason about locally. Keep standard output and standard error distinct
even though they have the same type. A launcher may use one for a protocol.

## Tasks and waiting

Use one calling convention across tasks and ordinary functions. A scope
that permits overlap must still work if all its jobs run sequentially.
A scope that requires overlap must refuse insufficient workers before
starting a producer that could block forever. Check both layouts against
the same program, including cancellation, drop order and panic propagation.

## Values that must be finished

Require explicit completion when closing can fail. A pending read keeps
the buffer borrowed until completion or acknowledged cancellation. An
unwind may abandon work, but it must still wait for the last user of the
buffer. Ending a task must leave its siblings' memory valid.

## Memory is explicit

Check the signature against inferred effects. Report the call chain that
allocates without a supplied allocator, waits without a deadline or
writes without a durability policy. Distinguish writing from waiting for
a device. A function can promise the first without paying for the second.
To flag hidden copies, first track which argument bytes reach an allocation.

## What Rust's std got wrong, and what bstd does

A machine-sized index says neither which table owns it nor how large that
table can be. Use a distinct index type per table and a checked width at
the boundary. The type lets a program reject cross-table lookups and keep
columns compact.

## SIMD

Require a scalar reference for each vector kernel and compare them over
all alignments, tails and empty inputs. Choose the fast path only when
the type establishes its preconditions. Byte equality, for example,
requires every equal pair to have identical bytes including padding,
and every identical representation to compare equal.
