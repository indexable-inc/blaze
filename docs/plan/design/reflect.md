---
status: plan
phase: partial
built: [compiler/src/rust/tests/comptime.zig]
summary: "Derive cache keys, migrations, contracts and layouts from the fields of a type."
date: 2026-11-09
---
# Libraries built on reflection

## Today

See `compiler/src/rust/tests/comptime.zig`.

[Field iteration](../../../compiler/src/rust/tests/comptime.zig) supplies the shared
primitive. Keep the following policies in packages so a user can choose a different one.

## What to derive

- Walk every field in declaration order to derive a key. Refuse an omitted field by
  name. For a pure function, include the code identity and argument keys so a body
  edit invalidates the cached answer.
- Compare derived persistent schemas with the previous version. Refuse an unversioned
  layout change and generate round-trip tests. Derive public wire schemas, argument
  descriptions and compatibility checks from the same types.
- Check recursively whether a type owns a cycle, capability, secret or mutable cell.
  On refusal, return the field path. Reuse that traversal for deep copies, structural
  diffs and memory profiles by type and field.
- Migrate live values by field name. Refuse a new field with no source or default.
  Replay interruptions against an oracle to catch lost state.
- Generate property tests from contracts. Draw inputs satisfying the parameter types
  and preconditions, then check each postcondition.
- Once constant code can produce types, derive columnar layouts, packed fields sized
  by ranges, and Parquet schemas from a single record definition. Use the field
  metadata to register components and derive inspector panels.
