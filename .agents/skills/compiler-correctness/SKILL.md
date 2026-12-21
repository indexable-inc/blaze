---
name: compiler-correctness
description: Load when changing language semantics, lowering, optimization or compiler cache reuse.
---

# Compiler correctness

## Native Zig compiler

Start at [the compiler map](../../../compiler/README.md). Use paths relative to `compiler/src/` below.

- Native `blaze check` does not yet type-check function bodies.
  For a body regression, make the entry point reach the affected function and instantiate
  the failing generic arguments. Assert the diagnostic or observable result.
  Use [build and test](../build-and-test/SKILL.md) for commands.
- Fix the first stage that loses information. Check inferred types in `sema/typeck/`,
  then the selected call in `sema/lower/call.zig`, before changing `ir/opt/` or `codegen/`.
- Try a library implementation first. If a primitive is missing, cover a second caller
  so the fix cannot depend on one method name or crate.
- For arithmetic rewrites, state the legal widths, signedness and overflow behavior.
  Check both sides at the boundary where the rewrite stops being valid.

## Native cache changes

- In `store/artifact_cache.zig`, use `Key.valId` for dependency bundles.
  Include crate name, version, content and features. Keep compression and placement out of the key.
- In `store/dep_fn_cache.zig`, use `Config.key` for a function.
  It includes dependency identity, path, monomorphization, target and optimization tier.
  Vary each changed input independently and check for stale hits.
- Preserve record order when splicing functions. Calls and pointers use record indices.
  Keep borrowed data within the mapping lifetime and respect the 512 MiB image limit.
- Share dependency summaries across bodies. A single item lookup must not rescan the workspace.
  Follow [record validation](../memory-and-data/SKILL.md#shared-records) before reuse.

## Older Rust compiler

For changes specific to the Rust front end in `crates/`, query items through
[`Items` and `Source`](../../../crates/blaze-surface/src/items.rs).
Keep target emission, storage and driver operations out of those queries.
