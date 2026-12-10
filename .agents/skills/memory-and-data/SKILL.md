---
name: memory-and-data
description: "How blaze holds memory and keeps what it computes: no allocation where none is needed, and one canonical 0-byte-stored-allocator container per family (`Vec<T>`, `String`, `Soa<C>`, `Map<K, V>`, `Set<K>`, `Buckets`, `Lists`, `BitCol`, `Box<T>`) taking `using alloc: Alloc<'_>` (via `Provide<Alloc<'_>>`) on growing methods, paired with `region tmp = Arena::new();` / `T in r` and automatic `DropWith<Alloc<'_>>` (0-instruction elision for `BumpAlloc` when `!needs_drop::<T>()`); never add new `Unmanaged*`, `Frame*`, `A*`/`B*`, or `<..., A: Allocator>` container duplicates (migrate existing ones toward unified `using alloc` types and delete duplicates); `Soa` + `BrandedIdx`, `Buckets`, `Lists`, `BitCol`/`SmallTagCol`, `packed_flags!`, and `archetypal!` for parallel columns/partitions/flags; footprint as the one measure reported and the kernel's limit as the one ceiling, with nothing admitting or throttling by memory; outputs as blaze-format records written once to the store, small ones read with pread into the task's frame and large plain arrays mapped read-only, the kernel's page cache the only cache; no state between requests that is not a record; persistence from one generic impl over `inline for`; bytes verified once per boot or fetch, never on each read; and caches keyed by code identity. Load before allocating, designing parallel arrays/SoA structs, adding a query result or anything persisted or kept between requests, touching blaze-mem, blaze-format, the store, the allocator or the memory ceiling, or caching a function's results. Finding where a build's memory went is the `debugging` skill."
---

# Memory and durable data

## bump-allocate (rule 11)

EVERY crate in blaze (compiler, runtime, tooling, shell, UI, config, parsers — not only compiler
internals) MUST be `#![no_std]` on `bstd` and `blaze-own` with `#![deny(blaze::std_use)]`,
`#![deny(blaze::implicit_allocator)]`, and `#![blaze::sans_io]` on every library core; only the
thinnest OS/GPU host driver boundary touches OS APIs, and even there collections still prefer
`bstd`/`blaze-own`. **Permanent unified container architecture
(`docs/plan/design/using-alloc-unification.md`):** maintain **one canonical 0-byte-stored-allocator
container per family** (`Vec<T>`, `String`, `Soa<C>`, `Map<K, V>`, `Set<K>`, `OrderMap<K, V>`,
`OrderSet<K>`, `Buckets`, `Lists`, `BitCol`/`SmallTagCol`, `Box<T>`,
`VecDeque<T>`/`FlatMap`/`BTreeMap`) taking **`using alloc: Alloc<'_>`** (backed by
`Provide<Alloc<'_>>`) on growing/allocating methods, paired with **`region tmp = Arena::new();` / `T
in r`** for lexical region binding and automatic **`DropWith<Alloc<'_>>`** teardown (**0-instruction
drop elision** for `BumpAlloc` when `!needs_drop::<T>()`). **NEVER add new `Unmanaged*`, `Frame*`,
`A*`/`B*`, or `<..., A: Allocator>` container duplicates** (`struct Foo<A: Allocator>`, `Vec<T, A>`,
`String<A>`, `AVec`, `AString`, `ABox`, `BVec`, `FrameVec`, `UnmanagedVec`, `Alloc<'a>` fields) —
migrate existing ones toward the unified `using alloc: Alloc<'_>` types and delete duplicates
(`whole-ports`, `one-concept-one-home`), enforced structurally by `stored_alloc_adts` in
`scripts/src/bin/ambient/sansio.rs` (`tools/ratchets/sans-io.txt`). First, don't allocate where a
borrow, a fixed buffer or the caller's buffer does: borrow instead of `to_owned`, `clone` or
`to_vec`; write text into the caller's sink with `blaze-text` (`Show`, `Writes::debug`, `text_in`,
`frame_text_in`), never `core::fmt` (`format!`, `write!`, `derive(Debug)`; the `fmt` ratchet); use
an array for a small `vec![..]`; pass an iterator on instead of `collect()`. Where an allocation is
needed, allocate by lifetime and name the allocator/region: a collection that lives within one task
uses the frame (`cx.frame()` / `region tmp = Arena::new();`), the request's lifetime uses the
request's allocator, what outlives the request is a record and not heap (`outputs-are-records`), and
no global allocator is reachable: the process heap is the `Heap` grant `main` names and passes down
(D173; see `docs/plan/design/memory.md`). Never expose or call general `.leak()`: to freeze
bump-allocated storage into an arena-lifetime slice or reference, require `BumpAlloc` (`&Frame`,
`ArenaLocal`, `&Inline`, `Bump<'a>`) and call `.into_bump_slice()`, `.into_bump_str()`,
`Box::into_bump_ref()`, or `frame.alloc_str()` / `frame.alloc_slice_copy()`. Only intentional
process-lifetime `'static` values may use `ProgramArena`, `Root::leak`, or `leak_static` (checked by
`blaze::heap_leak`). An allocator is never implied (`std::vec::Vec::new`, `vec![]`, `collect`,
`Box::new`, `String::from`, `format!`, `to_string`, `to_owned`, `to_vec`, a `clone` of an owning
value), and no comment stands in for one: `// alloc: <why>` keeps nothing, and an item that must
keep an implied allocator says why with `#[expect(blaze::implicit_allocator, reason = "..")]`.
`blaze::implicit_allocator` enforces this, and `blaze::hot_alloc` for what a call reaches;
`scripts/src/bin/allocs.rs` holds each crate's `// alloc:` lines left to convert, its `expect`s and
its lines naming `Global` to a list that only shrinks.

See [docs/plan/design/using-alloc-unification.md](../../../docs/plan/design/using-alloc-unification.md).

## deterministic-output (rule 25)

Nothing of the machine is in what is kept or shared: no absolute path, host name, user, time,
address or thread order in a key, a record or an output. Two builders of one key, on any machine,
produce byte-identical values: that is what lets the machine's store keep one copy for every
checkout, and a remote cache, where one is chosen, serve a record instead of making it, so it is a
protocol requirement, and a push refuses a key whose bytes differ from what the cache holds. How:
make a path relative to its root (the workspace, the toolchain, the registry archive) before it
enters a key; fill a time or an absolute position in only when printed; order by construction, never
by arrival. No output (an object, a diagnostic's order, a store key, a profile row's identity)
depends on hash-map iteration order, thread timing, addresses or the wall clock. Hashers have fixed
seeds, except a table whose keys an attacker may pick (names, paths, literals), which is keyed by a
`blaze_hash::SipKey`: random when nothing persists its layout and nothing output depends on where a
key lands, or `blaze_ids::index_key` of its content when an image lays it out; a hot one may instead
be adaptive (`blaze_hash::adaptive`): the fixed hash until a lookup walks a run no honest keys make,
then a random `SipKey` for good. Anything iterated into output is sorted or ordered by construction;
a test builds twice and compares bytes.

## one-memory-measure (rule 50)

The footprint (macOS `phys_footprint`, Linux's cgroup charge) is the one measure of blaze's memory,
because it is the number the kernel enforces: every build reports it, per build and per task, beside
live bytes per tag, and nothing reports resident bytes as the memory. The kernel's limit (the
cgroup's, the machine's) is the one ceiling. Memory is kept small by design, not by control: a
task's scratch is its frame, what outlives a task is a record on disk (`outputs-are-records`),
nothing is held between requests (`no-state-between-requests`), and the pool is bounded by cores. So
nothing admits a task by a forecast of its memory, wounds or preempts one, throttles commits through
a gate, gives memory back on a ladder, or releases the front end at a threshold. The machinery that
did this (admission and its giveback, the machine ledger, wound-wait, blaze-mem's gate and budget,
the engine's heap per tag and its malloc override) was deleted with the daemon on 2026-11-15, but
for blaze-graph's `admission`, which is to go: never bring it back, and a change that seems to need
it is a sign the structure it compensates for should go (`sota-first`). Live bytes per tag say who
holds memory; the gap between footprint and live is memory freed but kept and is a bug to find an
owner for, never a number to tune a threshold around.

See [.agents/skills/memory-and-data/SKILL.md#the-model](../../../.agents/skills/memory-and-data/SKILL.md#the-model).

## outputs-are-records (rule 51)

A value that outlives the task that made it (a query result, a compiled function, a unit's object
code) is a blaze-format record: no pointer, position-independent, written once and read in place
through its `Persist::Ref`. A small record is read with one `pread` into the asking task's frame and
is gone when the task ends. A large plain array (a crate surface's tables, a file image, object
code) is mapped read-only and read in place. The kernel's page cache is the only cache: blaze keeps
no buffer pool, evictor or second copy of its own, so memory after a request is the kernel's to
reclaim and counts nothing against blaze. Records are immutable and a store file is removed whole
(pruned at start by what the roots name, under a byte cap), never truncated or rewritten while it
can be mapped, so a mapping never faults past its end. The store's buffer pool, collector and
tenants that exist today are to be deleted by the target design: do not put new outputs on them. A
new persisted type gets `Persist` from the one generic impl over `inline for` (`#[blaze::reflect]`
on the struct) once that lands, never a new hand-written impl; until then a hand-written one names
the generic impl's issue. Its round-trip test is the `testing` skill's.

See [crates/blaze-format/src/lib.rs](../../../crates/blaze-format/src/lib.rs).

## cache-by-code-id (rule 52)

A cache of what a function returns is keyed by that function's behaviour identity,
`fn_info(&f).code_id` (a Merkle hash of its code and everything it reaches; const eval does not
answer `fn_info` yet), together with its arguments, so an edit to the function or anything it calls
makes new keys and old entries are never read again; garbage collection drops them later. Nothing
invalidates entries by hand, compares timestamps or keeps a dependency list beside the key. A
function the identity walk cannot follow (a `dyn` it cannot see through, a body that does not lower)
is an error naming it, never a cache keyed on less.

See [docs/plan/design/comptime.md](../../../docs/plan/design/comptime.md).

## no-state-between-requests (rule 70)

A command (`blaze run`, `test`, `check`, `build`) is one process: it checks the certificate, does
the work on a pool bounded by cores, writes records and exits. Nothing is kept between requests that
is not a record (`outputs-are-records`). There is no `blaze watch` and nothing builds on save: an
edit is often one of several that belong together (a transaction, as an agent makes them) and the
states between are invalid, so a build happens only when asked. A build may leave a helper process
behind when that makes the next build faster: it has an expiry, never builds on its own, and holds
only what a fresh process could rebuild from records (mapped pages, the edited crates' tables,
interners and dense ids), so killing it loses nothing. Live patching that keeps a running program's
state is wanted later, not now: an edit makes new code records and the program runs again. Interners
and dense ids live for the process, a task's scratch for the task (`bump-allocate`). The daemon that
broke this (its query graph kept across requests, its warm tables, process statics and images) was
deleted on 2026-11-15. Do not bring back anything like it: a cache, a warm table, a memo kept for
the next request, or a decision that depends on what an earlier request left in memory is written as
a record instead, or kept in the helper as a copy a fresh process rebuilds. The test: kill the
process between any two requests, and the next answer equals the uninterrupted one byte for byte
(`persisted-state-round-trips`).

## verify-once (rule 74)

Every check has one place where it happens and a value that proves it happened; code that needs the
checked thing takes the proof, so checking twice cannot be written and skipping the check cannot
either. (1) A proof is a type only its checker can make (`Verified<Segment>`, `Certified`,
`Holds<K>`), branded with what it is valid for (the snapshot, the boot, the generation) so it cannot
outlive it. Checking consumes the unchecked value and returns the proof; there is no way to ask for
a check of something already proved. (2) A proof at a coarse level is the proof for everything under
it: a certified request checks nothing below it; an unchanged crate surface means no dependent is
looked at; a unit manifest that holds settles every body it names without a lookup each; only under
a parent that moved is the next level compared. (3) An equal key is followed by no other check
(`keys-cover-every-input` is what makes that sound). A read list is verified at most once per item
and snapshot, and its result is filed under the new key so the next request hits by key. (4) Bytes
are verified once per boot or fetch, never on each read: a segment this process wrote is trusted; a
segment from an earlier boot is checked in full once and the result recorded in the manifest; a
fetched segment's signature and digest are checked once at fetch and recorded; a read of a record in
a verified segment checks nothing. (5) A file is hashed again only when its stat stamp moved (the
racy-stamp rule decides the edge case); with a watcher journal, only the paths the journal names are
looked at. (6) A put of bytes the store already holds writes nothing, and nothing syncs on the edit
path. The counters that show it are checks per kind per request; a second check of one thing in one
snapshot is a bug the simulation's oracle catches. This is `type-then-lint-then-rule` applied to
verification: the type makes the second check impossible to write. The same holds for all work: it
is done once, or not at all. Never compute at request time what a key computed before the work can
skip (`granular-caching`): an equal key is a hit, with no other check. Never rebuild what a record
already holds (`outputs-are-records`), never hold in memory what a fresh process could rebuild from
records (`no-state-between-requests`), and never write what the store already holds. How: for each
step on a hot path, ask what makes it necessary on this request; if the answer is "it might have
changed", find the key, stamp or proof that says whether it did and skip on that. Count checks and
recomputes per kind per request in the profile; a second of one thing in one snapshot is an
invariant the simulation's oracle checks.

See [docs/plan/design/bottom.md](../../../docs/plan/design/bottom.md).

## work-once (rule 77)

Merged into rule 74, `verify-once` (`compiler-correctness` skill).

## pgo-by-default (rule 86)

Performance telemetry closes the loop automatically: seed cold runs with static loop/cold estimates
(`PgoSiteTable::estimate_static`), persist exponentially decayed cross-run `BPG1` profiles across
reboots and worktrees (`PgoSiteTable::merge_decayed`), key JIT code records by PGO tier for
zero-warmup reuse, feed persisted PGO into bottom-up SCC LTO (`blaze-lir::lto`) and Profile-Guided
Linting (`blaze-lint::pgo`), and consume persisted PGO by default in `blaze build`. Use
`bstd::sync::CachePadded` (128B) for contended atomics and `bstd::mem::{SmallVec, GenMap, KindSet,
interp_search_by_prefix}` on hot paths so one code path scales from Macs to 128-core servers.

See [docs/plan/design/auto-perf.md](../../../docs/plan/design/auto-perf.md).

## soa-for-parallel-vecs (rule 95)

Never pass or store bundles of three or more equal-length parallel `Vec` columns indexed by the same
entity/node/block/row id, nor `K` separate same-type vectors for fixed-`K` partitions, nor
`Vec<Vec<T>>`, nor parallel `Vec<bool>`/`Vec<u8>` flag columns. Separate parallel vectors duplicate
`(ptr, len, cap)` headers, multiply allocator traffic and power-of-two doubling waste, and repeat
bounds checks on every column access. Reach for the canonical 0-byte-stored-allocator `using alloc:
Alloc<'_>` data-oriented primitives (migrating existing `Unmanaged*`/`Frame*`/`A*` duplicates toward
them; never adding new duplicates, see `docs/plan/design/using-alloc-unification.md`): (1)
**`Soa<C>`** (+ `soa!` + `BrandedIdx<'len>` / `with_soa_branded` / `with_soa_cols!`) — 16 B header,
1 alignment-sorted slab, single length proof; (2) **`Buckets`** (`BucketCounts` / `BucketBuilder`) —
1 contiguous backing buffer + `[u32; K]` section ends instead of `K` separate vectors; (3)
**`Lists`** — flat CSR replacing `Vec<Vec<T>>`; (4) **`BitCol` / `SmallTagCol`** (wired into
`BrandedBitCol`), **`bstd::packed_flags!`** for bitflags, and **`archetypal!`** for heterogeneous
enum tables. Keep separate vectors only for genuinely different-length append logs, and wrap those
in narrow push-only/drain-only views (`narrow-collection-views`).

See [docs/plan/design/using-alloc-unification.md](../../../docs/plan/design/using-alloc-unification.md).

## The model

Every byte has an owner chosen by how long it lives, and what outlives a task is not heap.

| What | Lives | Where it goes |
|---|---|---|
| Scratch of blaze's own code in a task | the task | the task's `Frame` (`blaze_mem::frame::task`), freed whole when the task ends |
| A long task's scratch, item by item (a function, a body) | one item | the task's frame, reset to a marker after each item, so the peak is one item's scratch |
| A small record a task reads | the task | one `pread` into the task's frame |
| A large plain array (a crate surface's tables, a file image, object code) | while mapped | a read-only mapping of the store file; the kernel's page cache holds it |
| A task's output: a body's results, an instance's code, object code | past the task | a blaze-format record written once to the store |
| Names, types, paths | the process | the interner's tables (`u32` IDs) |
| Small, long-lived, rare | the process | the process heap `main` is granted and passes down (D173) |
| Constant text | the program | a `&'static str` (`concat!`, const_format), not `format!` into a `String` |

Nothing lives between requests but records (`no-state-between-requests`): a command's process
exits, and an optional helper between commands holds only what a restart could rebuild from
records; nothing depends on it for correctness.

Why the gap between footprint and live happens: memory goes back to the kernel a page at a time,
and a page goes back only when every block on it is free. When a big task's scratch shares pages
with long-lived data, a few live blocks pin each page, and the freed scratch stays counted.
Separating by lifetime (a frame reset per item, records on disk, a process that exits) is what
lets a task's memory leave when it ends; a release call or a purge threshold cannot undo a mixed
page, and a gate that throttles commits only counts it.

Why pread and read-only maps, and no pool of our own: the kernel's page cache already caches the
store's files, shares them between processes and drops them under pressure without counting them
against blaze. A private pool would be a second cache of the same bytes, with its own evictor to
tune. A small record is cheaper to copy into the frame than to map. A large array of plain data is
read in place from a read-only mapping. Store files are immutable and removed whole, so a mapped
page is never dirty and never vanishes under a reader. Prior art: Relax's store (one file per
crate version, a sorted index, payloads mapped).

## Checking it

- Where memory went in a build: the `debugging` skill (counters, task peaks, the breakdown by tag).
- `blaze::implicit_allocator` refuses any allocation whose allocator is not named in the code,
  and `Global` named directly; no comment keeps one. It judges the call site, not the
  bytes, and cannot see vendored code: a task's global-heap bytes, per tag and task, are the
  counting allocator's.
- A new persisted type: a round-trip test (the `testing` skill), and `Persist` from the generic
  impl once it lands.

## What exists, and what the target deletes (2026-11-13)

- Kept: blaze-mem's frames (`frame.rs`); blaze-format (`Persist`, records read in place); `for
  const` and `for<F: Field<T>>` bounds (blaze_comptime phase 2); const heap (`const_allocate`,
  `const_make_global`) in the const evaluator; tags for reporting only.
- Still to delete: blaze-graph's `admission`. Do not extend it (`one-memory-measure`).
- Planned: frame markers per item in long tasks; the generic `Persist` over `for const`; the
  store in the target's form (small records by pread, plain arrays mapped, pruning at start by
  roots under a byte cap); per-instance code records; `fn_info(&f).code_id` answered by const
  eval; types from const code (`type_of!`, phase 3).
