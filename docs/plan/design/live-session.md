---
status: plan
summary: "Carry values through type edits and restarts without repeating external effects."
date: 2026-12-23
phase: partial
built: [compiler/src/project/live_session.zig, compiler/src/project/live_host.zig, compiler/src/cli/behavior.zig]
---
# A session that stays alive

## Today

See `compiler/src/project/live_session.zig` and `compiler/src/project/live_host.zig` and `compiler/src/cli/behavior.zig`.

The [session](../../../compiler/src/project/live_session.zig) checks the whole
function. Keep facts about types and loans across cells so that checking a new
cell costs only its own work. Show checking, compilation, linking, loading and
forking separately in `:time`. Aim for less than 50 ms for an independent cell.

## Values that survive edits

When a local type changes, carry its values over by
[field name](live-code.md#state-that-outlives-its-type). Refuse the edit at
the first incompatible field. Keep old code alive for stored closures and
function pointers.

Let a reader request a sample of a result without running its cell again.
Under memory pressure discard unbound results oldest first. Report an evicted
result by name if a later cell tries to use it.

## It helps, and says so

When saving a session as a program, flag copies the [session](../../../compiler/src/cli/behavior.zig)
inserted. A copy that cost little once can be expensive on every iteration.
Preserve the accepted edits so the program does what the session did.

## After a restart

Restore declarations from cell text. Recompute values on demand only when
their cells have no I/O. For a cell with external effects, name the cell and
show how to request another run. Use the same rule when a new grant requires
a new host.

A failed cell can leave a file written or a message sent even when the
[host](../../../compiler/src/project/live_host.zig) rolls back every binding.
Report which effects occurred. A return code alone cannot tell the reader.
