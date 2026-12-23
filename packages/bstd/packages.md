# Split bstd into packages

## Today

A program that wants one module of [bstd](src) gets the names of all of them.
Move each module to its own package so a path such as `yaml::parse` can select just that dependency.
Repeating the dependency in a manifest would give the two lists a chance to disagree.

## Migration

1. Start with modules that depend on no others. Leave a re-export in bstd while callers move.
2. Move callers to the package and remove the re-export. Keep what every program needs
   (`print`, `Text`, `assert`, `Vec`) in the edition prelude.
3. Delete the empty bstd package. Drop the crate name prefix when the [manifest migration](../../compiler/src/rust/package/project-file.md) finishes.
