# Split bstd into packages

## Today

A program that wants one module of [bstd](src) gets the names of all of them.
Move each module to its own package so a path such as `yaml::parse` can select just that dependency.
Repeating the dependency in a manifest would give the two lists a chance to disagree.

The [runtime](/packages/runtime/src/lib.bl) owns the task context and capabilities.
Keep the dependency one way as the remaining modules move out. Programs using
the facade still reach those same types through bstd.

## Write or adopt, never depend

Blaze is self-contained. For every crates.io dependency, tests included, take the first option that fits.

1. Remove it if nothing needs it.
2. Use an existing package and add what it lacks.
3. Write the small part we need as a tested package in `packages/NAME`.
4. Adopt larger work in `packages/NAME` with its licence and origin. Keep only what we use and maintain it here.

## Migration

1. Start with modules that depend on no others. Leave a re-export in bstd while callers move.
2. Move callers to the package and remove the re-export. Keep what every program needs
   (`print`, `Text`, `assert`, `Vec`) in the edition prelude.
3. Delete the empty bstd package. Drop the crate name prefix when the [manifest migration](/compiler/src/rust/package/project-file.md) finishes.
