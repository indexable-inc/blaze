# Blaze source guide

- [Compiler map](compiler/README.md) links the pure cores to their crate roots.
- [Edition and dual canonical projection](../../docs/plan/design/edition.md) covers safe defaults,
  `|>`, postfix `.match` and the identity contract for the `.rs` mirror and `.cdb` snapshot.
- [Memory and data](../skills/memory-and-data/SKILL.md) covers allocation lifetimes and persistence.
  See [unified containers](../../docs/plan/design/using-alloc-unification.md) for `cap::Vec`,
  allocator brands and checked bstd APIs.
