---
name: changing-code
description: Load before adding a helper, changing a shared interface or editing Zig in the native compiler.
---

# Changing code

Use [orientation](../must_read_blaze/SKILL.md) to choose the implementation.
Check [the build gates](../build-and-test/SKILL.md) for the affected areas.

## Before adding an abstraction

- Search [tools/homes.txt](../../../tools/homes.txt) before adding a crate, file or helper.
  Extend the listed implementation. Register a new shared concept in sorted order.
- Trace the old interface through producers, readers, scripts, tests and stored formats.
  Migrate all callers together and remove obsolete aliases, wrappers and decoders.
  For incompatible records, change the format identity so older bytes cannot be misread.
- Accept a slice or iterator when a function only reads elements.
  Give different roles distinct types when swapping two arguments would still compile.
- Use a private constructor to check an invariant once. Require the checked type at each consumer.
  If types cannot prevent a recurring mistake, add a lint or a simulation that detects a planted violation.

## Idiomatic Zig 0.17.1

Apply these conventions in the native compiler under `compiler/`.

- Give unrelated indices distinct `enum(u32)` types. Encode instruction fields in a
  `packed struct(u32)` when the layout is part of the contract.
- For more than four fixed strings, use `std.StaticStringMap` with `initComptime`.
  Handle misses before an exhaustive switch on the resulting tag.
- Use `std.MultiArrayList` for columns that grow together.
  Reacquire column slices after any operation that might reallocate.
- Use `std.heap.FixedBufferAllocator` for bounded scratch and `std.heap.ArenaAllocator`
  for values freed together. Register `errdefer` immediately after acquiring each resource.

For Rust allocation and validation, see [memory and data](../memory-and-data/SKILL.md).
For effect handling, see [runtime code](../runtime-code/SKILL.md).
