---
status: plan
summary: "One shared memo (D226): `bstd::sync::Memo<K, V, A>`, Sync, one value a key published once and read lock-free in place, its compute run with no lock held (first publish wins, the loser's value checked by `agree`), an `Err` never kept, at most `most` keys. Purity is a bound: the compute must be `bstd::sync::Immutable` (no `UnsafeCell`, no `&mut` in what it captures); `AssumedPure` is the counted escape. The lint `blaze::thread_bound_cache` flags a `RefCell`/`Cell`/`UnsafeCell` field around a map, set, vec or option, with a per-crate ratchet. Records' `beginnings` and `extensions` are ported and `text_marks` peeks; the rest of Records, by cache, and what still blocks deleting MAX_CODE_WORKERS."
date: 2026-11-27
---
# A shared memo whose compute is pure (D226)

## Why

`blaze test` on blaze took 1,726 s with code making capped at `MAX_CODE_WORKERS = 16`
(test-serving.md): `Records` (crates/blaze-ladder/src/front2/source.rs) memoizes through
`RefCell`/`Cell` in the worker's frame, which is not `Sync`, so every worker holds its own copy
of the suite's names records. Each such cache was written by hand, thread-bound, with nothing
saying its computation is pure. This makes that class unwritable: one memo, shareable, whose
compute is checked pure by type (class 6 of the 2026-11-27 cleanup).

## The memo (packages/bstd/src/sync/memo.rs)

`Memo::new(MemoOpts { name, alloc, most, agree })`; `get(&K) -> Option<&V>`;
`get_or_compute(K, F) -> Result<&V, MemoError>` with `F: FnOnce(&K) -> V + Immutable`;
`get_or_try_compute(K, F) -> Result<&V, MemoTryError<E>>`; `get_or_try_compute_assumed(K,
AssumedPure<F>)`; `len`, `most`, `name`. No removal, no `&mut V`, no `RefCell`/`Cell`.

- **Shape.** 64 shards, each a 128-byte line holding an `AtomicPtr` to an open-addressed table of
  entry pointers and a writer lock (blaze-hash's `ShardLock` seam; blaze-core's named `MapLock`
  in the memo, blaze-check's mutex in the model). An entry is one block of the memo's allocator,
  published by a Release store; readers take Acquire loads and no lock. A table doubles past
  three quarters; old tables are kept until drop, so no reclamation is needed and `A` and `V`
  need not be `'static` (as `SharedMap`'s must).
- **No lock across the compute; the first publish wins.** A missing asker computes with no lock
  held, then takes its shard's lock for a probe and a store. If the key was published meanwhile
  it gets the first value and drops its own. Chosen over claim-and-wait (D179's parking
  CLAIMED) because a code worker is a thread that cannot park, so a wait would block it behind
  a computation of any length, every pure lookup would carry a deadline's `Stopped`, and a
  compute that asks its own key would wait on itself. Purity makes racing values equal; the
  extra work is at most one computation per racing asker.
- **Agreement checked.** `Agree::By(eq)` compares a loser's value with the winner's; unequal is
  an impure compute and panics naming the memo (rule 20: it fails the job). `Agree::Unchecked {
  reason }` exists for a value with no equality.
- **Failures.** The `Err` of `get_or_try_compute` goes to its asker alone and nothing is
  kept, so the next asker computes again, meets the failure and files it in its own log. A
  failure that is a fact of the key is a value (`V = Result<T, F>`) that every reader must
  handle. A failure is never kept as an absent or default answer.
- **Bounds.** `most` keys (`MemoError::Full`); a refused allocation is `MemoError::Refused`.

## Purity: option (b), a bound (interim, enforceable now)

A fifth effect (option a) contradicts extensions.md §6, which removes the effect attributes, and
the effect summary that would check it is not built. So purity is a type: `pub unsafe auto trait
Immutable` with `!Immutable` for `UnsafeCell<T>` and `&mut T`. A closure has the trait exactly
when its captures do, so a compute over `&Cell`, `&RefCell`, an atomic, a lock, a `&mut` or a
`dyn` without `+ Immutable` does not compile. `Memo` and `PublishOnce` have manual impls: they
are set once per part. Holes, each owed to an edition rule rather than to this type:

- a `static` with interior state (extensions.md §6.1, "hidden state");
- `unsafe`;
- ambient IO.

One premise is unchecked: what a compute captures is fixed for the memo's life.
`AssumedPure::new(reason, f)` is the named, greppable escape. It has one use today, `beginnings`,
whose `&Records` holds `Cell`s. The switch row (compiler/tools/dev/switches.txt) deletes it once `&Records`
is a shared read-only view. Needs bstd's lib.rs features `auto_traits` and `negative_impls`.

## Proofs (packages/bstd/src/sync/memo/tests.rs)

- **Plain.** A value is computed once and read at one address, a failure is not kept, and the
  bound refuses with a name. A racing loser gets the winner's entry; a loser that disagrees
  panics. On 8 threads asking 64 overlapping keys, every reader of a key gets one address, each
  key is computed at most once per asker, a later ask computes nothing, and every value is
  dropped once. A probe of `Immutable` accepts closures over `&str`, `&[u64]` and a `&Memo`; it
  refuses closures over a `Cell`, an atomic and a `&mut`.
- **Model** (`--cfg blaze_check`, DPOR). Two threads ask keys {0, 1} in opposite orders. Every
  reader of a key gets one entry, at most two computes, a re-ask computes nothing, and the run
  explores more than one execution. A nested ask in one shard ends. Three planted bugs
  (`MemoPlant`) must each be found:
  - `OverwriteOnPublish`: two entries for one key;
  - `RelaxedPublish`: an entry read before its bytes are ordered;
  - `LockAcrossCompute`: a self-deadlock.

## The lint (crates/blaze-lint/src/rules/thread_bound_cache.rs)

`blaze::thread_bound_cache` flags, outside test code, a struct field typed `RefCell<`, `Cell<`
or `UnsafeCell<` around a map, set, vec or option (`Option`, `VecDeque`, or a name ending in
`Map`, `Set` or `Vec`). The lint gives advice by default. Each crate's count can only fall, and a
crate denies the lint at zero: blaze-ladder, blaze-scope, blaze-typeck and the blaze-cli engine
modules go first. The seed counts below come from `rg` over field lines outside `tests/` and
`*tests.rs`. They are approximate: `#[cfg(test)]` modules are included and multi-line fields
are missed. The ratchet script writes the exact counts from the rule's own findings.

| crate | fields | crate | fields | crate | fields |
|---|---|---|---|---|---|
| blaze-ladder | 64 | blaze-fmt | 3 | blaze-sim | 1 |
| blaze-cli | 31 | blaze-engine | 3 | blaze-remote | 1 |
| blaze-scope | 12 | blaze-core | 3 | blaze-reclaim | 1 |
| harness | 10 | stdx | 2 | blaze-flow-lower | 1 |
| blaze-std | 7 | blaze-typeck | 2 | blaze-data | 1 |
| blaze-graph | 4 | blaze-launch-rt | 2 | blaze-borrow | 1 |
| blaze-trace, blaze-mem | 3 each | | | total | 155 |

## Records, by cache

| cache | pure of its key? | state |
|---|---|---|
| `beginnings` | yes (binary searches over immutable rows); a void answer is a failure | **ported**: `Memo`, `Err(Voided)` not kept, through `AssumedPure` until `&Records` is `Immutable` |
| `extensions` | yes (file 0's text) | **ported**: `Memo` with `most = crates`; the root text read outside it, an unread root not kept (before: kept as NONE) |
| `marks` | yes now: `text_marks` peeks `origin_parts` (**made**, source.rs: local and safe, since it only stops a removal and the entry is two slices) | blocked by the log (its gaps) and the `Alloc<'n>` frame |
| `origin_parts` | kept, never taken (now a memo of the read) | blocked by `Loader`'s `Rc<RefCell>` hand-off: make it a `Memo` beside the items memo |
| `local_starts` | yes if `build` is | blocked by `build` taking `&Records` (not `Immutable`) and the frame |
| `paths.proofs`, `items.open`, blaze-scope `seen`/`current`/`atoms` | yes (see test-serving.md) | blaze-scope's `RecordItems`/`ItemsRecord`: not this lane's paths |
| `incoherent` | yes | a `PublishOnce`, its slice in a shared allocator |
| `log` | **no: logic state** | spec only. One log per make (the asking make's): `Records` methods file into a `&Log` the make hands in, not `self.log`. `Maker::void` reads that make's log. Not local to source.rs: every `NamesSource` method's signature and the makers change |
| plants, statistics, `scratch` | n/a | construction-time options, atomics, a per-walk `&mut` |

## What still blocks deleting MAX_CODE_WORKERS, in order

1. Every memo's storage moves from the worker's `Frame` (`Alloc<'n>`, `Bump<'n>`, `!Sync`) to a
   `SharedAlloc`. Then `Memo<.., SharedAlloc>` is `Sync`.
2. There is one log per make, not per `Records` (above).
3. blaze-scope's `RecordItems`/`ItemsRecord` memos and `Loader`'s `Rc<RefCell>` become `Memo`s
   and `PublishOnce`s.
4. `load: &dyn Load` becomes `Load + Sync`, along with its implementers (`StoreLoad`'s
   `unserved`).
5. `marks`, `local_starts`, `incoherent` and `origin_parts` go onto `Memo`/`PublishOnce`;
   plants and statistics become options and atomics; `scratch` is handed in.
6. A make's scratch frame is separated from the session memo (`LazyProgram`/`Store`/`Front2`,
   test-serving.md).
7. `Records: Sync` is asserted. `AssumedPure` in `key_beginning` is deleted, along with the cap.
