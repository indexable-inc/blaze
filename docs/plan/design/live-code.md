---
status: plan
summary: "Migrate module state by field name and seal modules for targets that forbid runtime loading."
date: 2026-12-23
phase: partial
built: [packages/live, compiler/src/rust/mono/module.zig]
---
# Replacing code while it runs

## Today

See `packages/live` and `compiler/src/rust/mono/module.zig`.

[Live](../../../packages/live/README.md) can replace code while the program owns
the data. The [compiler](../../../compiler/src/rust/mono/module.zig) checks a
module's whole image because an effect row alone cannot tell whether a pointer
will survive unloading. Even a borrow with a short lifetime can point into the
module's constants.

## State that outlives its type

Let the host hold private module state without knowing its type. On reload, give
the new module the old bytes and their description. Copy fields by name. A new
field takes its declared default. If a field changes type or lacks a required
default, name it and keep the old code and state running.

Route calls between modules through the host so that either module can leave
independently.

## Where the bytes come from

Use the same `Code<F>` interface for code supplied directly from memory. Where
the platform forbids runtime loading, seal the module at link time. A sealed
call should become a direct call that the optimizer can inline.
