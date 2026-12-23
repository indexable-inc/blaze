---
status: plan
summary: "Check multiple configurations together and infer when each item is needed."
date: 2026-11-15
phase: partial
built: [packages/cond]
---
# Presence conditions in records

## Today

See `packages/cond`.

Use [presence conditions](../../../packages/cond/src/lib.rs) in compiler
records. Assigning every switch before checking a module can produce
exponentially many copies of the same scope.

## Lookups and reuse

Attach the conjunction of module and item conditions to each declaration.
Report duplicate names only with a valid configuration that sees both.
Intersect lookup alternatives with the current path and group equal results
by disjunction. Continue once per distinct result, including absence.
Bound simultaneous outcomes and decision nodes. Report exhaustion as
incomplete with the item and lookups responsible.

Store the covered configurations with the record. Reuse it only if the
requested condition implies coverage and all reads still hold, including
absent atoms. Recompute over the union on a coverage miss. Pass stable
variable keys between workers. Compare against checking each configuration
alone, including layout and build scripts that depend on target facts.

## Features

Identify a feature by package, version, host or target side and name.
Propagate conditions to a fixed point. A strong dependency feature
activates the dependency, while `x?/g` enables `g` only where `x` is
already active. Split a unit only if the dependency selected differs.

## Reachability

Distinguish unused items, test-only uses and other conditional uses.
Keep the used and unused conditions in each finding. Suppress duplicate
findings for members covered by their owner. Preserve public callers
outside the workspace.

Offer a cfg edit only when a simple predicate describes all uses exactly.
Remove any proposed edit that would strand a reference, then repeat until
the set stops shrinking. Recheck every affected configuration together
before writing.
