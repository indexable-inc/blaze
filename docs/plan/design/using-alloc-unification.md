---
status: plan
summary: "Permanent container unification (Option A): one 0-byte-stored-allocator container per family taking `using alloc: Alloc<'_>` via `Provide<Alloc<'_>>`, lexical `region` / `T in r` binding, automatic `DropWith<Alloc<'_>>` with 0-instruction `BumpAlloc` elision, the 12 canonical containers replacing ~65 duplicates, 6 Wave-0 compiler prerequisites (G1-G6), and Waves 1-5 whole-tree migration to `stored_alloc_adts = 0`."
date: 2026-12-02
phase: unstarted
---
# Unified `using alloc` Containers (Option A)

## Decision

Blaze adopts **Option A (`using alloc: Alloc<'_>` + `Provide<Alloc<'_>>` + Arena 0-instruction drop elision)** as the permanent long-term container architecture across `crates/blaze-own`, `crates/blaze-std`, and the entire workspace (approved 2026-12-02; supersedes keeping parallel `Frame*`, `Unmanaged*`, `A*`/`B*`, and `<..., A: Allocator>` container families).

- **Zero stored allocator bytes:** every container carries only its data header (e.g. `16 B` `(ptr, len, cap)` for `Vec<T>` / `String` / `Soa<C>`), never an allocator pointer or generic `A: Allocator`.
- **Ambient-free contextual allocation (`using alloc: Alloc<'_>`):** allocating and growing methods declare `using alloc: Alloc<'_>`, supplied statically or dynamically through `Provide<Alloc<'_>>` without threading a manual `alloc` argument through every call or duplicating container types per allocator kind.
- **Lexical regions (`region` / `T in r`):** `region tmp = Arena::new();` binds a region scope and `T in r` ties a container's storage lifetime to region `r`, preventing cross-allocator misuse and use-after-free statically at compile time.
- **Automatic `DropWith<Alloc<'_>>` with 0-instruction Arena elision:** compiler-elaborated teardown invokes `DropWith<Alloc<'_>>` at every exit (`return`, `?`, overwrite, unwind). When the region's allocator implements `BumpAlloc` and `!needs_drop::<T>()`, teardown elides to **0 instructions** (reclaiming the entire arena in O(1) on region exit).
- **Hard ban on new duplicates:** never add new `Unmanaged*`, `Frame*`, `A*`/`B*`, or `<..., A: Allocator>` container duplicates (`rule 11`, `rule 24`, `rule 30`). Existing duplicates migrate in Waves 1-5 and are deleted completely until `stored_alloc_adts = 0` in `scripts/src/bin/ambient/sansio.rs` (`tools/ratchets/sans-io.txt`).

## The 12 Canonical Containers (Replacing ~65 Duplicates)

One canonical 0-byte-stored-allocator type per family replaces all stored-allocator (`Vec<T, A>`, `AVec`, `BVec`), arena (`Frame*`), and branded heap (`Unmanaged*`) duplicates:

| # | Canonical container | Replaces (deleted on port) | Core layout / notes |
|---|---|---|---|
| 1 | `Vec<T>` | `Vec<T, A>`, `AVec`, `BVec`, `FrameVec`, `UnmanagedVec` | 16 B (`u32` len/cap default, width-parameterized `LenIdx`) |
| 2 | `String` | `String<A>`, `AString`, `BString`, `FrameString`, `UnmanagedString` | 16 B UTF-8 over `Vec<u8>` |
| 3 | `Soa<C>` | `Soa<C, A>`, `ASoa`, `FrameSoa`, `UnmanagedSoa` | 16 B single alignment-sorted slab + `BrandedIdx<'len>` |
| 4 | `Map<K, V>` | `HashMap<K, V, A>`, `AMap`, `FrameMap`, `UnmanagedMap` | Swiss table, explicit hasher (`FixedState`/`KeyHasher`/`Blake3Hasher`) |
| 5 | `Set<K>` | `HashSet<K, A>`, `ASet`, `FrameSet`, `UnmanagedSet` | Swiss set over `Map<K, ()>` |
| 6 | `OrderMap<K, V>` | `IndexMap`/`OrderMap<K, V, A>`, `FrameOrderMap`, `UnmanagedOrderMap` | Insertion-ordered map with dense index table |
| 7 | `OrderSet<K>` | `IndexSet`/`OrderSet<K, A>`, `FrameOrderSet`, `UnmanagedOrderSet` | Insertion-ordered set |
| 8 | `Buckets<T, const K: usize>` | `Buckets<T, K, A>`, `FrameBuckets`, `UnmanagedBuckets` | 1 contiguous backing buffer + `[u32; K]` section ends |
| 9 | `Lists<T>` | `Lists<T, A>`, `FrameLists`, `UnmanagedLists` | Flat CSR (`items` + `ends`), replaces `Vec<Vec<T>>` |
| 10 | `BitCol` / `SmallTagCol` | `BitCol<A>`, `FrameBitCol`, `UnmanagedBitCol`, `FrameSmallTagCol`, `UnmanagedSmallTagCol` | Bit-packed boolean and narrow tag columns (`BrandedBitCol`) |
| 11 | `Box<T>` | `Box<T, A>`, `ABox`, `BBox`, `FrameBox`, `UnmanagedBox` | 8 B (`16 B` unsized), 0-inst dealloc on `BumpAlloc` |
| 12 | `VecDeque<T>` / `FlatMap<K, V>` / `BTreeMap<K, V>` | `VecDeque<T, A>`, `FrameDeque`, `SortedMap`/`FrameSortedMap`, `BTreeMap<K, V, A>` | Ring buffer, small sorted flat map, ordered B-tree (`BTreeSet` paired) |

## Wave-0 Compiler Prerequisites (6 Gates: G1-G6)

All 6 language/compiler gates land in `crates/blaze-typeck`, `crates/blaze-borrow`, and lowering/codegen before workspace migration starts (see also [drop-with.md](drop-with.md) and [memory.md](memory.md)):

1. **G1 — Receiver-region binding & UAF prevention:** tie every container value `T in r` to its owning region `r` so growing, mutating, or returning a value out of an expired `region` or against a mismatched allocator is a compile-time borrow/region error (preventing cross-allocator free and use-after-free statically).
2. **G2 — `Provide<Alloc<'_>>` resolution:** resolve `using alloc: Alloc<'_>` clauses from enclosing `region` bindings, `using` parameters, or explicit `with` providers with strict uniqueness (0 or 2+ ambiguous providers is a hard compile error; zero silent fallback).
3. **G3 — Multi-impl `DropWith` + Arena 0-instruction elision:** allow specialized `DropWith<Alloc<'_>>` / `DropWith<&Arena<'_>>` dispatch so concrete `BumpAlloc` regions with `!needs_drop::<T>()` compile teardown to 0 instructions, while heap/linear regions emit exact deallocation.
4. **G4 — Structural composite auto-`DropWith`:** derive `DropWith<Alloc<'_>>` automatically for structs and enums whose fields implement `DropWith<Alloc<'_>>` (or `Drop`), eliminating manual teardown boilerplate across nested ADTs.
5. **G5 — Trait & closure `using` clauses:** permit `using alloc: Alloc<'_>` on trait methods, `dyn Trait` vtables, and closures/iterators so generic adapters (`Extend`, `CloneIn`, sinks, codecs) compose seamlessly without dropping out of `using` context.
6. **G6 — Multi-region signatures:** support functions spanning two or more distinct regions (e.g. scratch `region tmp` plus caller output `using out: Alloc<'out>`, `T in out`) with explicit region annotations and zero ambiguity between scratch and output allocations.

## Rollout: Waves 1-5 (`stored_alloc_adts = 0`)

Each wave performs atomic whole-ports (`rule 24`) via `crates/blaze-codemod` and parallel crate-group lanes, deleting replaced types in the same batch so no alias or legacy family survives:

- **Wave 1 (1/5) — Core `bstd` / `blaze-own` containers:** implement the 12 canonical `using alloc: Alloc<'_>` containers and `DropWith` / `BumpAlloc` elision in `crates/blaze-own` and re-export through `crates/blaze-std`, with DST + leak/failure tests.
- **Wave 2 (2/5) — Codemod & diagnostics:** add `crates/blaze-codemod` rewrites converting `Frame*` / `Unmanaged*` / `A*` / `Vec<T, A>` signatures, `region` scopes, and `DropWith` removals automatically, plus a `blaze-lint` check forbidding new duplicate families.
- **Wave 3 (3/5) — Leaf & foundation crates:** port `blaze-data`, `blaze-cbor`, `blaze-json`, `blaze-toml`, `blaze-tab`, `blaze-format`, `blaze-text`, `blaze-hash`, and `blaze-item-merkle` in parallel disjoint batches.
- **Wave 4 (4/5) — Compiler & runtime crates:** port front end, `blaze-typeck`, `blaze-borrow`, `blaze-lir`, `blaze-emit`, `blaze-graph`, `blaze-engine`, `blaze-cli`, and UI/VT/CAD/GPU crates in parallel crate groups.
- **Wave 5 (5/5) — Final deletion & ratchet lock:** delete every remaining `Unmanaged*`, `Frame*`, `A*`/`B*`, and `<..., A: Allocator>` container type, drive `stored_alloc_adts = 0` in `tools/ratchets/sans-io.txt`, and lock the gate permanently.
