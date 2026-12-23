---
status: plan
phase: partial
built: [compiler/src/rust/tests/effects_own.zig]
summary: "Check exact effect declarations and prove when loops terminate."
date: 2026-11-12
---
# Exact effects

## Today

See `compiler/src/rust/tests/effects_own.zig`.

A positive list lets the reader see every possibility at once. An upper bound
can go stale when a callee stops allocating or blocking. An exact declaration
should report the stale word as well as a missing one.

## What a caller gives

Apply exactness to the [definition's own effects](../../../compiler/src/rust/tests/effects_own.zig).
Charging a generic function for every callback would force it to list effects
that most callers never supply.

## What is declared, and where it comes from

A function's own `#[blaze::expect(..)]` replaces its nearest module default.
A trait method bounds every implementation. An implementation can narrow
the bound but cannot widen it. Check exactness only for a body with its own
declaration. A default, a trait obligation and a trusted declaration are bounds.

For a missing word, show the shortest call chain to the operation and where
the allowance came from. For an excess word, offer removal only when the
effect is proved absent across supported profiles. Treat unresolved calls
conservatively. Failure to inspect a body cannot justify removing a word.

## Proving a loop ends

Find each cyclic component of the control-flow graph. Prove that a block in
it can run only finitely often, remove the block and repeat for every remaining
cycle. A counted loop needs an invariant limit, a counter that cannot be
aliased, and a positive step in the same direction on every path around the
loop. A checked step may panic, which also ends the path. A wrapping step
needs a proof it cannot wrap. For instance, a strict upper bound and a single
increment by one per turn suffice.

Compare the proof with exhaustive execution of small bounded graphs. Include
a path bypassing the increment, a nested cycle, and a counter that wraps.
