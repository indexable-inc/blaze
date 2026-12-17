---
status: plan
summary: "One container per family, allocator provenance, checked bstd values and the remaining workspace migration."
date: 2026-12-02
phase: partial
built: [crates/blaze-own/src/cap.rs, crates/blaze-std/src/lib.rs]
---
# Unified containers

## Today

[`crates/blaze-own/src/cap.rs`](../../../crates/blaze-own/src/cap.rs) implements the vector family.
[`crates/blaze-std/src/lib.rs`](../../../crates/blaze-std/src/lib.rs) reexports `blaze_own::cap::Vec<T>` as
`bstd::cap::Vec<T>`. The workspace migration remains partial.

- **Layout.** Zero bytes store the allocator. `Vec<T> = VecIdx<T, usize>` stores a pointer,
  length and capacity (24 bytes on 64-bit). `CompactVec<T>` uses `u32` counters (16 bytes).
- **Provenance.** Supply `using alloc: Alloc<'_>` for growth via `Provide<'_, Alloc<'_>>`.
  Keep the original provider alive on every exit. Rebinding `alloc` cannot move a block
  to another heap. `DropWith<Alloc<'_>>` calls `free()`. `DropWith<Bump<'_>>` and
  `DropWith<Arena<'_>>` call `drop_in_bump()` and skip individual frees. Only these
  two paths guarantee zero instructions when `!needs_drop::<T>()`.
- **Brands.** When helpers might mix allocators, use `blaze_own::cap::BrandedVec<'id, T>`
  inside `bstd::brand::BrandedAlloc::scope`. Pass the scope's borrowed capability for
  growth and teardown. The [brand](../../../crates/blaze-own/src/indexed_vec.rs) ties
  the block to its allocator without storing a handle.
  Check indices independently with `as_slice().get(i)` or use a length-branded index
  for shared columns. Never assume growth preserves pointers.
- **Migration.** [Port callers together](unmanaged-conversion.md) and delete duplicate
  vector APIs. Preserve any address-stability requirement separately.

## Safety packs 1–4

Validate once at the boundary and pass the checked value onward. Unqualified names
below come from [`bstd::safety`](../../../crates/blaze-std/src/safety.rs).

| Boundary | API and guarantee |
|---|---|
| Layout and numbers | `bstd::safety::{Align, FiniteF32, FiniteF64}` require nonzero power-of-two alignment and exclude NaN and infinities respectively. |
| Decoding | `Depth<MAX>::descend` bounds recursion. Before reserving, `WireSlice::checked_reserve_count(count, min_elem_wire_bytes)` checks the minimum encoding fits unread bytes without overflow. A nonzero count needs a positive minimum. |
| Source identity | `FileOffset` is an absolute source byte position without `Hash`. Use the item-relative half-open `RelSpan` in keys. Filesystem offsets live in `bstd::fs`. |
| Slices and casts | `SliceSafeExt` makes splits, ranges and copies fallible. `IntNarrowExt` makes the treatment of discarded bits explicit. |
| Paths and links | `SafeRelPath::parse` checks portable relative names lexically. Enforce filesystem confinement separately. [`SafeUrl::parse`](../../../crates/blaze-std/src/safety/url.rs) checks site links before HTML escaping. |
| Secrets | [`bstd::secret::Secret<T>`](../../../crates/blaze-std/src/secret.rs) wipes inline storage on drop. `bstd::secret::SecretBytes<N>` wraps `Secret<[u8; N]>` and redacts debug output. Its reexport is `bstd::safety::Secret<N>`. Compare with `ct_eq`. |
| Publication | [`PublishedBool`, `PublishedU64` and `PublishedUsize`](../../../crates/blaze-std/src/sync/publication.rs) publish replaceable scalars with release/acquire ordering. `MonotonicCounter` saturates and uses relaxed ordering for statistics. |
| Terminal output | `truncate_utf8` preserves character boundaries within a byte budget. `sanitize_term_str` strips controls and escape sequences on display. |
| File replacement | [`bstd::fs::write_atomic(cx, dir, path, data)`](../../../crates/blaze-std/src/fs.rs) replaces a whole file beneath a writable directory. The new name may already be visible if parent sync fails. |
| Cleanup and retries | [`ScopeGuard`](../../../crates/blaze-std/src/safety/control.rs) runs cleanup on drop unless defused. `eintr_retry` counts the first call and makes at least one attempt. Never retry `close`. |
| Variable-length integers | [`CheckedLeb128`](../../../crates/blaze-std/src/safety/leb.rs) bounds signed and unsigned 64-bit operations to ten bytes. Decoding returns `None` on truncation or overflow. |
| Ordering and grouping | `sorted_entries(map, scratch)` borrows entries from a `bstd::map::Map` in ascending key order. `key_runs(slice, key)` groups adjacent equal keys. Sort first for one run per distinct key. |

## Container families

Use one family per operation across heaps and arenas. Each stores zero allocator bytes.

| # | Canonical container | Replaces (deleted on port) | Core layout / notes |
|---|---|---|---|
| 1 | `cap::Vec<T>` | allocator-specific vectors | `VecIdx<T, usize>`, scoped as `BrandedVec<'id, T>` |
| 2 | `String` | `String<A>`, `AString`, `BString`, `FrameString`, `UnmanagedString` | UTF-8 with `usize` counters |
| 3 | `Soa<C>` | `Soa<C, A>`, `ASoa`, `FrameSoa` | Single alignment-sorted slab + `BrandedIdx<'len>` |
| 4 | `Map<K, V>` | `HashMap<K, V, A>`, `AMap`, `FrameMap`, `UnmanagedMap` | Swiss table, explicit hasher (`FixedState` or `BuildKeyHasher`) |
| 5 | `Set<K>` | `HashSet<K, A>`, `ASet`, `FrameSet`, `UnmanagedSet` | Swiss set over `Map<K, ()>` |
| 6 | `OrderMap<K, V>` | `IndexMap`/`OrderMap<K, V, A>`, `FrameOrderMap`, `UnmanagedOrderMap` | Insertion-ordered map with dense index table |
| 7 | `OrderSet<K>` | `IndexSet`/`OrderSet<K, A>`, `FrameOrderSet`, `UnmanagedOrderSet` | Insertion-ordered set |
| 8 | `Buckets<T, const K: usize>` | `Buckets<T, K, A>`, `FrameBuckets`, `UnmanagedBuckets` | 1 contiguous backing buffer + `[u32; K]` section ends |
| 9 | `Lists<T>` | `Lists<T, A>`, `FrameLists`, `UnmanagedLists` | Flat CSR (`items` + `ends`), replaces `Vec<Vec<T>>` |
| 10 | `BitCol` / `SmallTagCol` | `BitCol<A>`, `FrameBitCol`, `UnmanagedBitCol`, `FrameSmallTagCol`, `UnmanagedSmallTagCol` | Bit-packed boolean and narrow tag columns (`BrandedBitCol`) |
| 11 | `Box<T>` | `Box<T, A>`, `ABox`, `BBox`, `FrameBox`, `UnmanagedBox` | One pointer for sized `T` |
| 12 | `VecDeque<T>` / `FlatMap<K, V>` / `BTreeMap<K, V>` | `VecDeque<T, A>`, `FrameDeque`, `SortedMap`/`FrameSortedMap`, `BTreeMap<K, V, A>` | Ring buffer, small sorted flat map, ordered B-tree (`BTreeSet` paired) |

## Wave-0 Compiler Prerequisites (6 Gates: G1-G6)

Track the remaining compiler work in `crates/blaze-typeck`, `crates/blaze-borrow`, and lowering/codegen during migration (see also [drop-with.md](drop-with.md) and [memory.md](memory.md)):

1. **G1 — Receiver-region binding & UAF prevention:** tie every container value `T in r` to its owning region `r` so growing, mutating, or returning a value out of an expired `region` or against a mismatched allocator is a compile-time borrow/region error (preventing cross-allocator free and use-after-free statically).
2. **G2 — `Provide<'_, Alloc<'_>>` resolution:** resolve `using alloc: Alloc<'_>` clauses from enclosing `region` bindings, `using` parameters, or explicit `with` providers with strict uniqueness (0 or 2+ ambiguous providers is a hard compile error; zero silent fallback).
3. **G3 — Multi-impl `DropWith` + Arena 0-instruction elision:** allow specialized `DropWith<Alloc<'_>>` / `DropWith<Arena<'_>>` dispatch so concrete `BumpAlloc` regions with `!needs_drop::<T>()` compile teardown to 0 instructions, while heap/linear regions emit exact deallocation.
4. **G4 — Structural composite auto-`DropWith`:** derive `DropWith<Alloc<'_>>` automatically for structs and enums whose fields implement `DropWith<Alloc<'_>>` (or `Drop`), eliminating manual teardown boilerplate across nested ADTs.
5. **G5 — Trait & closure `using` clauses:** permit `using alloc: Alloc<'_>` on trait methods, `dyn Trait` vtables, and closures/iterators so generic adapters (`Extend`, `CloneIn`, sinks, codecs) compose seamlessly without dropping out of `using` context.
6. **G6 — Multi-region signatures:** support functions spanning two or more distinct regions (e.g. scratch `region tmp` plus caller output `using out: Alloc<'out>`, `T in out`) with explicit region annotations and zero ambiguity between scratch and output allocations.

## Rollout: Waves 1-5 (`stored_alloc_adts = 0`)

Each wave performs atomic whole-ports (`rule 24`) via `crates/blaze-codemod` and parallel crate-group lanes, deleting replaced types in the same batch so no alias or legacy family survives:

- **Wave 1 (1/5) — Core `bstd` / `blaze-own` containers:** implement the 12 canonical `using alloc: Alloc<'_>` containers and `DropWith` / `BumpAlloc` elision in `crates/blaze-own` and re-export through `crates/blaze-std`, with DST + leak/failure tests.
- **Wave 2 (2/5) — Codemod & diagnostics:** use `crates/blaze-codemod` to port allocator-specific signatures, region scopes and teardown. Reject new duplicate families in `blaze-lint`.
- **Wave 3 (3/5) — Leaf & foundation crates:** port `blaze-data`, `blaze-cbor`, `blaze-json`, `blaze-toml`, `blaze-tab`, `blaze-format`, `blaze-text`, and `blaze-hash` in parallel disjoint batches.
- **Wave 4 (4/5) — Compiler & runtime crates:** port front end, `blaze-typeck`, `blaze-borrow`, `blaze-lir`, `blaze-emit`, `blaze-graph`, `blaze-engine`, `blaze-cli`, and UI/VT/CAD/GPU crates in parallel crate groups.
- **Wave 5 (5/5) — Final deletion & ratchet lock:** delete every remaining `Unmanaged*`, `Frame*`, `A*`/`B*`, and `<..., A: Allocator>` container type, drive `stored_alloc_adts = 0` in `tools/ratchets/sans-io.txt`, and lock the gate permanently.
