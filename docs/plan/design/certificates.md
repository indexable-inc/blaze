---
status: plan
summary: "Recheck a solver decision without repeating the search and extend this to expression types."
date: 2026-11-17
phase: unwired
built: [packages/cert]
---
# Certificates for trait goals

## Today

See `packages/cert`.

Have the solver emit a [certificate](../../../packages/cert/src/lib.rs).
Before repeating a search after an edit or accepting a fetched answer,
check the recorded questions and replay the derivation against current
facts. Solve again if either fails. Compare every reused result with a
fresh solve in differential tests.

## Remaining goals

Cover callable and async traits, aliases, unsizing, well-formedness and
builtin normalizations. Add projections from the environment, through
aliases and on objects, higher-ranked clauses, inference bindings and
coherence mode. Give questions a portable format, including constant
predicates whose arguments otherwise refer to an arena.

## Expression-level certificates

Keep each expression's type, typing rule and obligation certificates.
Reconstruct the type from child rows by matching. A method row must
record the selected impl and receiver adjustments to avoid a second
search. Record coercions explicitly. Invalidate a row when a signature,
field or answer it used changes.
