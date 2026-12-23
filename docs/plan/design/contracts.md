---
status: plan
summary: "Check native contracts on every return, generate counterexamples and use only proved facts in optimization."
date: 2026-11-02
phase: partial
built: [compiler/src/rust/names/builtin/attributes.zig]
---
# Function contracts

## Today

See `compiler/src/rust/names/builtin/attributes.zig`.

[Contract attributes](../../../compiler/src/rust/names/builtin/attributes.zig)
need runtime checks, generated tests and a proof path. Keep Rust semantics
for nightly attributes. Offer a conversion to native clauses only when it
preserves argument captures, evaluation order and the reference passed to
the postcondition.

## Checks

Check `requires` at entry and `ensures` on every successful return,
including early return through `?`. Evaluate the result once. A return in
a nested closure belongs to that closure. Type and borrow check the clauses
even when runtime checks are disabled.

Enable native checks by default in development and tests. Check native
clauses during constant evaluation. Name the function, clause and failed
call or return site. Reject a postcondition that would move the result or
read an unavailable argument. Keep machine overflow distinct from proof
over mathematical integers.

## Generated cases

Opt in because generated inputs can trigger side effects. Generate arguments
deterministically, discard cases outside the precondition and bound attempts.
Report exhaustion separately. Shrink a failure to a reproducible ordinary
test. The harness needs to observe a failed clause before an abort prevents
shrinking it. Report unsupported signatures by name.

## Optimization

A passing test cannot justify removing a check. Require a compiler
derivation or a checked proof for the exact body, arguments and clause.
Track that evidence in each caller that uses it. Invalidate on changes to
the proof, body or assumptions. Keep generated tests even with a proof,
since they exercise the translation from source to the proved model.
