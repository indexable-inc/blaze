# Split bstd into packages

## Today

[bstd](/packages/bstd/src/lib.rs) only re-exports other packages. The [runtime](/packages/runtime/src/lib.rs) owns task contexts and capabilities. The [prelude](/packages/prelude/src/lib.rs) names its dependencies directly.

Use the temporary [facade map](/packages/bstd/facade.txt) when moving callers. Each line pairs an old path with its destination. Match the longest prefix on whole path components and keep the suffix. For example, `bstd::cli::CommandSpec` goes to `blaze_cli::CommandSpec` while `bstd::cli::write_error` goes to `blaze_cli_output::write_error`. Expand grouped imports before lookup. A module assembled from several packages may have only individual item entries.

## Write or adopt, never depend

Blaze is self-contained. For every crates.io dependency, tests included, take the first option that fits.

1. Remove it if nothing needs it.
2. Use an existing package and add what it lacks.
3. Write the small part we need as a tested package in `packages/NAME`.
4. Adopt larger work in `packages/NAME` with its licence and origin. Keep only what we use and maintain it here.

## Migration

1. Keep the re-exports while callers move.
2. Move callers to the package and remove the re-export. Keep what every program needs
   (`print`, `Text`, `assert`, `Vec`) in the edition prelude.
3. Delete the empty bstd package. Drop the crate name prefix when the [manifest migration](/compiler/src/rust/package/project-file.md) finishes.
