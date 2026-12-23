---
status: plan
summary: "Share specialized calls by branch facts and control growth with a profile."
date: 2026-11-02
phase: partial
built: [compiler/src/ir/opt/specialize.zig]
---
# Specializing functions on constant arguments

## Today

See `compiler/src/ir/opt/specialize.zig`.

The [specializer](../../../compiler/src/ir/opt/specialize.zig) keys copies
by argument values. Share a copy across values when they decide exactly
the same branches. For example, 5 and 6 both disprove `n == 0`. Fold the
comparison but keep the original argument for every other use.

## Choosing copies

Rank candidates by the work eliminated per byte of growth. Break ties by
stable identity so block order cannot change the result. Bound copies per
callee and growth per caller. Reuse the same copy for recursion with the
same facts. When a profile restricts specialization to hot callers, include
it in the caller's key.

Keep copies local to direct calls. Function pointers and vtables retain
the original entry. Preserve the callee's source and backtrace identity
even for a separate copy of an inline-disabled function. Exclude naked
functions whose assembly cannot be duplicated.

Compare each specialized call against the original on the same arguments,
including distinct values sharing one copy. Check the emitted branch count
and that growth remains bounded with more candidates than slots.
