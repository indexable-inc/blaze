---
status: plan
summary: "Proposed crate queries, build specifications, richer session values and shared output for the REPL and agents."
---
# A typed project workspace

## Today

[The native REPL](../../repl.md) checks whole packages, keeps a restricted
set of declarations and offers a single project request per query. The
following designs are proposals.

## Crate queries

Expose workspace members in dependency order. Select reverse dependencies,
filter out procedural macros and dispatch a single batch per action. Support
`fixpoint`, `reachable_from` and `sccs` for recursive queries and cycles.
Keep compilation shared across selections, targets and test filters.

## Build specifications

Share a typed `BuildSpec` between the REPL and strict JSON input. Model JIT,
precompiled, bundle and standalone output with one `EmitMode`. Reject unknown
fields and incompatible options before starting work. Include profile feedback
and multi-target selection.

## Sessions and output

Persist pure tables, crate sets, specifications and relocatable closures in
versioned workspace-scoped snapshots. Mark live handles as ephemeral.
Consider session listing, reset, close, an environment default and a private
warm worker that can exit without losing committed state.

Return typed rows from [`blaze mcp`](../../repl.md#give-it-to-an-agent) beside its text. Render aligned tables in a terminal
and a compact schema followed by rows for agents. Give the test harness a
typed channel for individual results, including failures before normal exit.
