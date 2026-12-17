---
status: plan
summary: "How to port legacy vectors to cap::Vec while preserving allocator identity, lifetimes and address stability."
date: 2026-11-27
---
# Port legacy vectors

The [unified container contract](using-alloc-unification.md) supersedes the old split
between arena and heap collections. Choose storage by lifetime. Keep the vector API fixed.

1. Trace each buffer from construction through the last growth and teardown. Borrow a slice
   for read-only inputs. Separate per-item scratch from results returned to the caller.
2. Change fields, return types, constructors and all callers together to `cap::Vec<T>`.
   Supply `using alloc: Alloc<'_>` where storage grows. If helpers could mix providers,
   thread the scope's borrowed `BrandedAlloc` with `cap::BrandedVec`. Never infer allocator
   identity from a matching lifetime alone.
3. Preserve the old guarantees. [RegionVec](../../../crates/blaze-mem/src/region_vec.rs)
   reserves addresses and commits pages in place. Replace retained pointers with checked
   indices or establish stable storage before migrating. Preserve maximum lengths and
   failure behavior. Reserve known, validated counts before interleaving bump allocations.
4. Account for every element and block on success, early return and failure.
   [Contextual teardown](drop-with.md) must run before resetting the region. A worker
   receiving a view needs no authority to grow it.
5. Compare record bytes and hashes across the port. Serialize logical contents independently
   of counter width, capacity, backing address and allocator. Remove obsolete aliases once
   the last caller moves.
