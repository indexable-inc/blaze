# A typed project workspace

This serves the first half of [the goal](/packages/site-web/philosophy/philosophy.md#the-goal), fewer tokens until correct: an
agent asks one typed question about many crates and gets rows back, so it need not search text. The cost
is a query surface to learn and a session format to keep readable across versions.

## Package commands

From the workspace root, enter a package name to run its program or call a public function
with its code spelling. A library without a program uses a public `main` for the bare name.
A live binding with the same name wins. Tab completes package names and qualified functions.
For example, these cells inspect a command before requesting its result.

```
:complete bgit::st
:help bgit::status
commands().where(.name == "bgit::status")
bgit::status()
```

The rows have `name`, `help`, `parameters` and `capabilities`. A question mark marks
unknown requirements. The runtime checks reflected grants before calling the function.
For example, the directory for status must already be available to the session.
A query does not grant access.

The shell sends a qualified call or `commands()` to `blaze eval`. Use `:rs NAME`
to select a bare package explicitly. Calls with expression arguments compile in a separate
cell package and cannot refer to live process bindings. Package lookup starts on demand.
A complete listing visits every library. Use a qualified prefix for completion or an exact
name as the first predicate to limit signature inspection.

For other POSIX shells, run `blaze repl --launchers DIR` with an existing directory.
Each launcher invokes this compiler with an absolute package directory and forwards
the argument vector. A name conflict stops publication and leaves earlier files intact.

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

Who reads a session, and how its answers become text: [session layers](session-layers.md).
