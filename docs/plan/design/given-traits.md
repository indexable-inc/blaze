---
status: plan
summary: "Explain failed field bounds and verify automatic traits across editions."
date: 2026-12-23
phase: partial
built: [compiler/src/rust/types/solve/given.zig]
---
# Traits given by fields

Rust asks the author to promise a trait to downstream crates. In
[Blaze 2027](edition.md) we can change a type and its users together.
A field edit can remove a trait. Report every use that depended on it.

## Today

See `compiler/src/rust/types/solve/given.zig`.

The [solver](../../../compiler/src/rust/types/solve/given.zig) can name
one failing field. Show the full path from the outer type to that field.
Keep written derives until the compiler and patched library agree.

Compare clone, equality, formatted text and hash input with explicit
derives on records and variants. Include a custom formatter and map
lookup. Verify [cross-edition and resource cases](../../../compiler/src/rust/tests/sealed.zig)
and [signature output](../../../compiler/src/cli/sig_cmd.zig).
