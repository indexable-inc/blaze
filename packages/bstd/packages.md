# Split bstd into packages

## Today

A program that wants one module of [bstd](src) gets the names of all of them.
Move each module to its own package so a path such as `yaml::parse` can select just that dependency.
Repeating the dependency in a manifest would give the two lists a chance to disagree.

[Runtime](../runtime/src/lib.rs) owns `Io`, its capabilities, tasks and simulation.
Packages built on those types can depend on `blaze-runtime` directly.
The [facade](src/lib.rs) preserves the old paths, including the entry and test macros.
Keep fault controls with the code they perturb. The [runtime tests](../runtime/src/tests.rs)
and [facade tests](src/tests.rs) each have a private control.

The [runtime](../runtime/src/lib.rs) owns the task context and capabilities.
Keep the dependency one way as the remaining modules move out. Programs using
the facade still reach those same types through bstd.

## Migration

1. Start with modules that depend on no others. Leave a re-export in bstd while callers move.
2. Move callers to the package and remove the re-export. Keep what every program needs
   (`print`, `Text`, `assert`, `Vec`) in the edition prelude.
3. Delete the empty bstd package. Drop the crate name prefix when the [manifest migration](../../compiler/src/rust/package/project-file.md) finishes.
