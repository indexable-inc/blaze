//! The Heads stage's request table of frozen heads and each job's source for freezing them.
//!
//! THE CAUSE IT REMOVES (tempo, `engine-check --workers 16`, 2026-11-17: 15,221 of 17,644 stack
//! samples in engine_heads.rs `heads_of`, the stage unfinished at 725 s): each head of each task
//! was frozen over a source of its own, so every head's freeze lowered again every head it
//! needed, transitively, and evaluated again every constant, from nothing.
//!
//! THE DESIGN:
//! - ONE SOURCE A JOB ([`one_head`]): a job's head tasks freeze through one
//!   [`SeededHeads`], so a head the job needs is lowered and frozen once whatever task asks.
//! - OWNER TAGS (front2 tables/owned_reads.rs): the job's names reads go to a recorder with
//!   owners; a task enters its own cell for its own lookups, the source enters each cell for its
//!   freeze, so every cell's reads are its own, never its asker's.
//! - THE TABLE ([`HeadsOnce`]): request-wide, insert-only, concurrent (the tree's `SharedMap`),
//!   keyed by the cell (its want: the item's key holds its crate's prefix, which is the unit's,
//!   engine_heads.rs `head_cell`), each entry the frozen bytes, their meaning and the cell's own
//!   reads. Each shard consults its own outcomes before this table, freezing misses without
//!   waiting on other shards. At commit, duplicates must agree on the entire outcome, including
//!   dependency metadata. The table then serves later phases directly from its immutable slabs.
//!
//! A TASK'S READ LIST includes each cell owner's receiver-pointer reads (including its lang
//! rows). For each cell the task defines, [`task_reads`] adds that cell's own names
//! reads (its freeze's, and its task's own lookups), what its constants' evaluation read and the
//! text cells of the constants it holds, and the CELL of each head it read, placed as before
//! (engine_heads.rs `Owners::place`). A head read at its producing unit's cell ends there:
//! its cell's digest is its frozen bytes' meaning. A head without a producer is followed: its
//! own reads and its heads are the reader's too, as before.
//!
//! A DEPENDENCY'S HEAD (lane H8) is read as its [`Cover`]: the `WHOLE` cell of each crate whose
//! names it and the heads it read, transitively, were frozen from, made once a request and kept
//! in the table. Every names read of a dependency crate is kept at its record's `WHOLE`
//! ([`coarse`]), in an entry's reads and a task's list alike. A dependency changes in no edit
//! loop, so the grain costs no rerun; it bounds a head task's list by the crates of its scope,
//! where before each task kept every names cell of `core` and `std` its heads were made from.
//!
//! WHERE THE STAGE'S MEMORY WAS (tempo, 2026-11-18: the Heads stage ended holding 46.6 GB of
//! heap over 20,183 head tasks), by reading: each task's read list, about ten thousand cells of
//! 49 bytes (892 MB in 1,408 lists, the coordinator's measure), kept three times to the phase's
//! merge: in its [`crate::engine_heads`] `WorkedHead::reads`, again in its units' union
//! (`UnitsMade::reads`, the first unit's list not freed), and in its row (`Done::reads`, 81 bytes
//! a cell): about 20,183 x 10k x 179 B = 36 GB. The table itself (one entry a distinct cell,
//! keyed by the dependency's own key, never a reader's unit) holds each head's bytes once.
//!
//! A CLOSED DEPENDENCY'S HEAD IS VALID BY ITS KEY (lane H9): a dependency none of whose closure
//! is a member (engine_seeds.rs `CrateAt::closed`) has text a fetched pack's, named by its crate
//! key, so its head's record is keyed before the freeze (engine_seeds.rs `dependency_key`: its
//! names record's key, the cell, the form's version, the tool). The table finds it under that
//! key in the request's immutable mounts or committed snapshot ([`KnownHeads::known`]).
//! New freezes stay in the table across waves. [`HeadsOnce::seal_dependencies`] groups
//! them for downstream readers and the answer commit. A reader takes its crate's `WHOLE` cell alone
//! ([`task_reads`]): no [`Cover`], which stays for a dependency that depends on a member.
//!
//! WHY IT IS SOUND: a frozen head is a function of its cell and the names it read (head.rs
//! `freeze_seeded`); a reader's bytes are a function of its own reads and the bytes of the heads
//! it read. So when anything a read head was made from moves, either that head's bytes move (its
//! cell's digest moves and the reader is entered at the next wave) or they do not, and then the
//! reader's bytes cannot move either (early cutoff). A cell whose digest is not its bytes'
//! meaning (a text cell) proves nothing of the bytes: there the reads are followed.
//!
//! A FAILED HEAD ALSO HAS ONE OUTCOME (lane HF1; rule 77). THE CAUSE IT
//! REMOVES (tempo, 2026-11-18: the Heads stage 577 s, 98.9% of it under `alone`): a shared
//! source answered a failure by the order it was asked in, so every failed head was frozen again
//! over a source of its own, every head it needed lowered again from nothing. Now the source keeps
//! each cell's OWN failure (front2 tables/head.rs `SeededHeads::failure`: its typed reason, or its
//! DIRECT need, the first of its own demand order that did not freeze; and its own reads), a
//! function of the cell alone, so:
//! - [`publish_since`] puts each cell that failed in the job's source into the table as a
//!   [`FailedEntry`]: its words (engine_head_notes.rs `Reason` of its own reason, or of the
//!   `Again` naming its need), the need, its own reads by owner, the heads it read. Two equal
//!   failures of one cell: the first kept, the second counted (`failed_twice`); other words or
//!   another need a typed refusal ([`OnceError::UnequalFailure`], rule 21); a cell both frozen and
//!   failed too ([`OnceError::FrozenAndFailed`]).
//! - the table answers a failed cell as `NotTheirs::Failed` with its words ([`KnownHeads::known`]),
//!   so later phases reuse it, and a cell that needs it fails naming it.
//! - [`one_head`] answers a failed head from its entry, its reads the entry's and its heads'
//!   followed as a frozen head's are ([`reads_from`]). Only tests use the `Sources::Head`
//!   strategy, which gets its words from its own source's kept failure.
//! A failure that is no cell's own (no text, a chain too deep, too many attempts: bounds of one
//! ask) is not kept by the source and stays as the task's own, as before.
//!
//! THE MEASURE (rule 67, [`profile`]): cells frozen against freezes done (the floor: each once),
//! cells failed against failures published (the floor: each once), heads frozen alone (the
//! floor: 0 with the job sources), signatures lowered, cells found in the table, freezes made
//! twice by a race, and constants evaluated against distinct constants.

use crate::guarded::Scratch;
use blaze_ladder::Covariant;
use core::cell::{Cell as LocalCell, RefCell};
use core::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering};
use core::time::Duration;
use std::sync::OnceLock;

use blaze_cas::plain::Snapshot;
use blaze_core::lock::{Lock, Signal};
use blaze_drive::{Key, Name};
use blaze_engine::{CellId, SVec, Task, View};
use blaze_id::{CrateItemKey, ItemKey as LibKey};
use blaze_ids::ContentId;
use blaze_ladder::front2::buckets::{ImplShelf, ShelfSource, TableSet, check_framed, impl_tables_name, impl_tables_task};
use blaze_ladder::front2::consts::ConstFail;
use blaze_ladder::front2::heads::{Store, Want};
use blaze_ladder::front2::index::Index;
use blaze_ladder::front2::keys::{Keys, Origin, checker_of};
use blaze_ladder::front2::source::{NamesSource, Records};
use blaze_ladder::front2::tables::head::{ConstValues, FreezeScratch, HeadCells, HeadDone, Known, KnownHeads, NotTheirs, SeededHeads, WANT_BYTES, cell_id as head_cell_id, head_task_with_key, want_bytes};
#[cfg(test)]
use blaze_ladder::front2::tables::head::{KnownClaim, SeededHeadsOpts};
use blaze_ladder::front2::tables::owned_reads::{BothOwners, OwnedRecorder, ReadOwners};
use blaze_ladder::front2::tables::recorder::{ReadSink, Recorder, RecorderOpts, TableRead};
use blaze_ladder::front2::tables::seeds::MOST_CELLS;
use blaze_ladder::front2::tables::task::cell_id;
use blaze_ladder::front2::tables::view::Tables;
use blaze_ladder::front2::receiver::Pointers;
use blaze_own::pod::bytes_of_slice;
use blaze_own::{Alloc, SharedAlloc, Vec};
use blaze_scope::expansion_records::StretchBump;
#[cfg(test)]
use bstd::cx::Cx;
use bstd::mem::Frame;
use bstd::sync::CachePadded;

use crate::CliError;
use crate::engine_check::global::Globals;
use crate::store::record_codec::Decoded;
use crate::engine_seeds::{DependencyFinder, HeadRecords, KEY_BYTES, Keyed};
use crate::engine_head_consts::{HeadConsts, PreparedStretch, UnplacedIn, source_read, text_cell};
use crate::engine_head_notes::{Cause, head_result, leak, published};
use crate::engine_heads::{HeadAt, MOST_HEAD_READS, Owners, Subjects, names_read};
use crate::engine_tasks::WHOLE;

const SLAB_SHARD_BITS: u32 = 7;
const SLAB_SHARDS: usize = 1 << SLAB_SHARD_BITS;
const SLAB_LOCAL_BITS: u32 = 32 - SLAB_SHARD_BITS;
const SLAB_LOCAL_MASK: u32 = (1 << SLAB_LOCAL_BITS) - 1;
const SLAB_INNER: usize = 512;
const SLAB_OUTER: usize = 512;
const SLAB_SHARD_CAP: u32 = 512 * 512;

/// Mixes `want`'s key bytes into a uniform shard selector for [`SliceSlab`] without ambient
/// thread IDs (rule 25, rule 75).
fn shard_of_want(want: Want) -> u64 {
    let bytes = want_bytes(want);
    let mut acc = u64::from(bytes.first().copied().unwrap_or(0));
    for chunk in bytes.chunks_exact(8) {
        let mut word = [0u8; 8];
        word.copy_from_slice(chunk);
        acc = (acc ^ u64::from_le_bytes(word)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
    acc ^ (acc >> 32)
}

/// Compact handle into a sharded [`SliceSlab`] (`0` denotes the empty slice `&[]`).
/// High [`SLAB_SHARD_BITS`] bits encode the shard (`0..128`); low [`SLAB_LOCAL_BITS`] bits encode
/// the 1-based local index within that shard (`1..=SLAB_SHARD_CAP`), so non-empty refs are always
/// non-zero even in shard `0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub(crate) struct SliceRef(u32);

type SlabBucket<T> = Vec<OnceLock<blaze_own::Box<[T], SharedAlloc<'static>>>, SharedAlloc<'static>>;
type SlabOuter<T> = Vec<OnceLock<SlabBucket<T>>, SharedAlloc<'static>>;

struct SlabShard<T> {
    next: AtomicU32,
    outer: OnceLock<SlabOuter<T>>,
}

/// Safe, lock-free-on-read, 128-way sharded append-only store of boxed slices owned by
/// [`HeadsOnce`] (and `RequestTable::decoded_deps`). Each shard is 128 B [`CachePadded`] (rule 86)
/// with lazily initialized buckets, eliminating global atomic contention across 128 workers while
/// freeing everything when its owner drops (zero `leak_static()`, zero `unsafe`).
pub(crate) struct SliceSlab<T> {
    shards: Vec<CachePadded<SlabShard<T>>, SharedAlloc<'static>>,
    alloc: SharedAlloc<'static>,
}

impl<T: Copy> SliceSlab<T> {
    pub(crate) fn new(alloc: SharedAlloc<'static>) -> SliceSlab<T> {
        let mut shards = Vec::with_capacity_in(SLAB_SHARDS, alloc);
        for _ in 0..SLAB_SHARDS {
            shards.push(CachePadded::new(SlabShard { next: AtomicU32::new(0), outer: OnceLock::new() }));
        }
        SliceSlab { shards, alloc }
    }

    pub(crate) fn push(&self, shard_hint: u64, items: &[T]) -> Option<SliceRef> {
        if items.is_empty() {
            return Some(SliceRef(0));
        }
        let mut copy = Vec::with_capacity_in(items.len(), self.alloc);
        copy.extend_from_slice(items);
        self.push_vec(shard_hint, copy)
    }

    pub(crate) fn push_vec(&self, shard_hint: u64, items: Vec<T, SharedAlloc<'static>>) -> Option<SliceRef> {
        if items.is_empty() {
            return Some(SliceRef(0));
        }
        let shard_mask = u64::try_from(SLAB_SHARDS - 1).ok()?;
        let shard_idx = usize::try_from(shard_hint & shard_mask).ok()?;
        let shard_u32 = u32::try_from(shard_idx).ok()?;
        let shard = self.shards.get(shard_idx)?;
        let raw = match shard.next.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |at| {
            (at < SLAB_SHARD_CAP).then(|| at + 1)
        }) {
            Ok(at) => at,
            Err(_) => return None,
        };
        let local_one = raw.checked_add(1)?;
        if local_one > SLAB_LOCAL_MASK {
            return None;
        }
        let slot = usize::try_from(raw).ok()?;
        let hi = slot / SLAB_INNER;
        let lo = slot % SLAB_INNER;
        let outer = shard.outer.get_or_init(|| {
            let mut buckets = Vec::with_capacity_in(SLAB_OUTER, self.alloc);
            for _ in 0..SLAB_OUTER {
                buckets.push(OnceLock::new());
            }
            buckets
        });
        let bucket = outer.get(hi)?;
        let inner = bucket.get_or_init(|| {
            let mut slots = Vec::with_capacity_in(SLAB_INNER, self.alloc);
            for _ in 0..SLAB_INNER {
                slots.push(OnceLock::new());
            }
            slots
        });
        let cell = inner.get(lo)?;
        if cell.set(items.into_boxed_slice()).is_err() {
            return None;
        }
        Some(SliceRef((shard_u32 << SLAB_LOCAL_BITS) | local_one))
    }

    pub(crate) fn get(&self, r: SliceRef) -> &[T] {
        if r.0 == 0 {
            return &[];
        }
        let local_one = r.0 & SLAB_LOCAL_MASK;
        let Some(raw) = local_one.checked_sub(1) else {
            return &[];
        };
        let Ok(shard_idx) = usize::try_from(r.0 >> SLAB_LOCAL_BITS) else {
            return &[];
        };
        let Ok(slot) = usize::try_from(raw) else {
            return &[];
        };
        let hi = slot / SLAB_INNER;
        let lo = slot % SLAB_INNER;
        self.shards
            .get(shard_idx)
            .and_then(|shard| shard.outer.get())
            .and_then(|outer| outer.get(hi))
            .and_then(|bucket| bucket.get())
            .and_then(|inner| inner.get(lo))
            .and_then(|cell| cell.get())
            .map_or(&[], |boxed| &boxed[..])
    }
}

/// `'static` handle stored inside `HeadsOnce::cells` (`SharedMap` requires `V: 'static`).
#[derive(Clone, Copy, Debug)]
struct StoredEntry {
    want: Want,
    member: bool,
    bytes: SliceRef,
    out: ContentId,
    reads: SliceRef,
    blooms: SliceRef,
    semantic_deps: SliceRef,
    heads: SliceRef,
    consts: SliceRef,
    record: Option<(Key, Key)>,
}

/// `'static` handle stored inside `HeadsOnce::failures`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StoredFailedEntry {
    want: Want,
    cause: Cause,
    needs: Option<Want>,
    reads: SliceRef,
    heads: SliceRef,
}

/// `'static` handle stored inside `HeadsOnce::covers`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StoredCover {
    cells: SliceRef,
    members: SliceRef,
}

/// The complete result of evaluating a named constant. Only primitive nodes
/// returned by `Consts::body_prim_ty` cross the evaluation store boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ConstAnswer {
    bits: u128,
    ty: Option<blaze_typeck::PNode>,
}

impl ConstAnswer {
    fn from_eval(store: &Store<'_>, c: LibKey) -> Result<Self, ConstFail> {
        let bits = *store.maps.const_bits.get(&c).ok_or(ConstFail::NotUsize { item: checker_of(c) })?;
        Ok(Self { bits, ty: store.maps.const_tys.get(&c).copied() })
    }

    fn file(self, store: &mut Store<'_>, c: LibKey) {
        store.maps.const_bits.insert(c, self.bits);
        if let Ok(v) = u64::try_from(self.bits) {
            store.maps.const_lens.insert(c, v);
        }
        if let Some(ty) = self.ty {
            store.maps.const_tys.insert(c, ty);
        }
    }
}

/// `'static` handle stored inside `HeadsOnce::const_cache`: evaluated constant plus the
/// exact `TableRead`s recorded during its evaluation (replayed into each hitting unit's
/// `eval_names` recorder so Rule 21 read lists stay 100% exact).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct StoredConst {
    answer: ConstAnswer,
    reads: SliceRef,
}

/// `'static` outcome stored inside `HeadsOnce::cells`: a cell is either frozen or failed, never
/// both (rule 21).
#[derive(Clone, Copy, Debug)]
enum CellOutcome {
    Frozen(StoredEntry),
    Failed(StoredFailedEntry),
}

/// Unified key for [`HeadsOnce::aux`] auxiliary request caches (evaluated constants, cross-unit
/// closed-dep constant bits, and on-demand member impl tables).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
enum AuxKey {
    Const([u8; 8], LibKey),
    ClosedConst(LibKey),
    MemberImpl(CrateItemKey),
}

/// `'static` handle stored inside `HeadsOnce::aux` for a member crate's on-demand impl tables:
/// 16-byte aligned framed bytes, digest, cell defines, and exact `TableRead`s so `tables_of`
/// reuses the built tables without running `impl_tables_task` a second time.
#[derive(Clone, Copy, Debug)]
struct StoredMemberImpl {
    framed: SliceRef,
    out: ContentId,
    defines: SliceRef,
    reads: SliceRef,
}

/// Unified value for [`HeadsOnce::aux`].
#[derive(Clone, Copy, Debug)]
enum AuxVal {
    Const(StoredConst),
    ClosedConst(ConstAnswer),
    MemberImpl(StoredMemberImpl),
}

/// Compile-time guarantee that `SliceSlab<u128>` satisfies `framed`'s 16-byte in-place alignment
/// (`buckets/records.rs: FRAMED_ALIGN == PAYLOAD_ALIGN == 16`) with zero `unsafe`.
const _: () = assert!(
    core::mem::align_of::<u128>() >= blaze_drive::record::PAYLOAD_ALIGN
        && blaze_drive::record::PAYLOAD_ALIGN == 16
);

/// Only constant evaluation and member impl replay need singleflight.
const FLIGHT_SHARDS: usize = 64;
const MOST_IN_FLIGHT_PER_SHARD: usize = 256;
const FLIGHT_WAIT_TIMEOUT: Duration = Duration::from_secs(30);
const MOST_MEMBER_IMPL_TABLES: usize = 1024;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum FlightKey {
    Const(([u8; 8], LibKey)),
    MemberImpl(CrateItemKey),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct InFlightEntry {
    key: FlightKey,
    token: u64,
}

struct FlightShard {
    entries: Lock<Vec<InFlightEntry, SharedAlloc<'static>>>,
    signal: Signal,
}

fn shard_of_crate_key(krate: CrateItemKey) -> u64 {
    let mut acc = 0x517c_c1b7_2722_0a95u64;
    for chunk in krate.0.0.chunks_exact(8) {
        let mut word = [0u8; 8];
        word.copy_from_slice(chunk);
        acc = (acc ^ u64::from_le_bytes(word)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
    acc ^ (acc >> 32)
}

fn shard_of_const_key(unit: [u8; 8], c: LibKey) -> u64 {
    let mut acc = u64::from_le_bytes(unit).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    for chunk in c.0.0.chunks_exact(8) {
        let mut word = [0u8; 8];
        word.copy_from_slice(chunk);
        acc = (acc ^ u64::from_le_bytes(word)).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
    acc ^ (acc >> 32)
}

/// RAII guard releasing a `MemberImpl` singleflight claim on every exit path (success, error, or
/// panic unwind, rule 20) and waking waiting peer workers.
struct MemberImplFlightGuard<'a, R: HeadRecords> {
    once: &'a HeadsOnce<R>,
    krate: CrateItemKey,
    token: u64,
}

impl<R: HeadRecords> Drop for MemberImplFlightGuard<'_, R> {
    fn drop(&mut self) {
        self.once.release_member_impl_flight(self.krate, self.token);
    }
}

/// RAII guard releasing a `const_flights` claim on every exit path (success, error, or panic
/// unwind, rule 20) and waking waiting peer workers.
struct ConstFlightGuard<'a, R: HeadRecords> {
    once: &'a HeadsOnce<R>,
    key: ([u8; 8], LibKey),
    token: u64,
}

impl<R: HeadRecords> Drop for ConstFlightGuard<'_, R> {
    fn drop(&mut self) {
        self.once.release_const_flight(self.key, self.token);
    }
}

/// Tees `TableRead`s into both the job's `eval_names` owner recorder (`primary`) and a per-eval
/// `Recorder` (`local`) so `OnceConsts` caches the exact `TableRead` slice without disturbing
/// `OwnedRecorder` cap or error handling.
struct TeeSink<'a, 'b> {
    primary: &'a dyn ReadSink,
    local: &'a Recorder<'b>,
}

impl ReadSink for TeeSink<'_, '_> {
    fn read(&self, read: TableRead) {
        self.primary.read(read);
        self.local.read(read);
    }

    fn binding(&self, module: LibKey, ns: blaze_surface::Namespace, name: &str) {
        self.primary.binding(module, ns, name);
        self.local.binding(module, ns, name);
    }
}

/// Wraps `BothOwners` for one `SeededHeads` batch to track whether the currently freezing cell is
/// a closed-dep cell (enabling cross-unit `closed_const_bits` hits in `OnceConsts` without losing
/// member `TableRead`s) and to time closed-dep freezing (`dep_freeze_ns`) via the injected clock
/// (rule 75, rule 88).
pub(crate) struct TrackedOwners<'a> {
    inner: BothOwners<'a, 'static>,
    once: &'a HeadsOnce,
    clock: &'a bstd::clock::Clock,
    /// Project reads relative to the frozen cell's crate, including recursive requests.
    interface_reads: bool,
    stack: RefCell<Covariant<'static, blaze_own::cap::Vec<(Want, bool)>>>,
    refusal: LocalCell<Option<&'static str>>,
    /// Absolute data-file indices read by constant evaluations in this ask.
    data_owners: RefCell<Covariant<'static, blaze_own::cap::Vec<(usize, Option<Want>)>>>,
    closed_depth: LocalCell<u32>,
    closed_started: LocalCell<Option<bstd::clock::Instant>>,
    dep_freeze_ns: LocalCell<u64>,
}

impl<'a> TrackedOwners<'a> {
    pub(crate) fn new(
        inner: BothOwners<'a, 'static>,
        once: &'a HeadsOnce,
        clock: &'a bstd::clock::Clock,
        alloc: Alloc<'static>,
        interface_reads: bool,
    ) -> TrackedOwners<'a> {
        TrackedOwners {
            inner,
            once,
            clock,
            interface_reads,
            stack: RefCell::new(Covariant::new(blaze_own::cap::Vec::new(), alloc)),
            refusal: LocalCell::new(None),
            data_owners: RefCell::new(Covariant::new(blaze_own::cap::Vec::new(), alloc)),
            closed_depth: LocalCell::new(0),
            closed_started: LocalCell::new(None),
            dep_freeze_ns: LocalCell::new(0),
        }
    }

    fn current(&self) -> Option<(Want, bool)> {
        self.stack.borrow().last().copied()
    }

    pub(crate) fn refuse(&self, why: &'static str) {
        if self.refusal.get().is_none() {
            self.refusal.set(Some(why));
        }
    }

    pub(crate) fn refused(&self) -> Option<&'static str> {
        self.refusal.get()
    }
}

impl ReadOwners for TrackedOwners<'_> {
    fn restart(&self, owner: Want) {
        self.inner.restart(owner);
        // Keep the file indices stable while dropping provisional attribution.
        for (_, cell) in self.data_owners.borrow_mut().iter_mut() {
            if *cell == Some(owner) {
                *cell = None;
            }
        }
    }

    fn enter(&self, owner: Want) {
        self.inner.enter(owner);
        let is_closed = matches!(self.once.keyed(owner), Keyed::Closed { .. });
        if is_closed {
            let depth = self.closed_depth.get();
            if depth == 0 {
                self.closed_started.set(Some(self.clock.now()));
            }
            self.closed_depth.set(depth.saturating_add(1));
        }
        // A direct task probes seeded_text_of before asking the source. Record
        // the same item dependency when this cell is first lowered recursively.
        if !is_closed {
            self.inner.names.read(TableRead::Names(blaze_scope::names_cells::NameCell::Item { key: owner.key() }));
        }
        let mut stack = self.stack.borrow_mut();
        let owner_alloc = stack.get().1;
        with alloc = owner_alloc { stack.push((owner, is_closed)); }
    }

    fn leave(&self) {
        self.inner.leave();
        let was_closed = self.stack.borrow_mut().pop().map_or(false, |(_, closed)| closed);
        if was_closed {
            let next = self.closed_depth.get().saturating_sub(1);
            self.closed_depth.set(next);
            if next == 0 {
                if let Some(began) = self.closed_started.take() {
                    let elapsed = self.clock.now().since(began).map_or(0, crate::engine_times::ns);
                    self.dep_freeze_ns.set(self.dep_freeze_ns.get().saturating_add(elapsed));
                }
            }
        }
    }
}

impl Drop for TrackedOwners<'_> {
    fn drop(&mut self) {
        if let Some(began) = self.closed_started.take() {
            let elapsed = self.clock.now().since(began).map_or(0, crate::engine_times::ns);
            self.dep_freeze_ns.set(self.dep_freeze_ns.get().saturating_add(elapsed));
        }
        let ns = self.dep_freeze_ns.get();
        if ns > 0 {
            self.once.add_dep_freeze_ns(ns);
        }
    }
}

/// One cell in the request's table: its frozen bytes, their meaning and the cell's own reads,
/// owned by [`HeadsOnce`] and reclaimed when `Stage::Heads` ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Entry<'a> {
    pub(crate) want: Want,
    /// Its item is a member crate's (its key's crate prefix is a member unit's): else a
    /// dependency's, whose reads are coarse ([`coarse`]) and whose readers take its [`Cover`].
    pub(crate) member: bool,
    /// The frozen head (the `BZFZ` form).
    pub(crate) bytes: &'a [u8],
    /// The bytes' meaning (head.rs `FrozenHead::meaning`): what a reader of its cell records.
    pub(crate) out: ContentId,
    /// Its own reads as cells, sorted, each once: its freeze's names reads, its constants'
    /// evaluation's (with the lang index's when it evaluated) and its constants' text cells.
    pub(crate) reads: &'a [CellId],
    /// Per-module 128-bit `ModBloom` masks accumulated on `ModNames`/`ModExports` reads while
    /// freezing this cell, sorted by `CellId`.
    pub(crate) blooms: &'a [(CellId, blaze_engine::ModBloom)],
    /// Sorted, deduplicated crate prefixes (`[u8; 8]`) semantically referenced while freezing this
    /// head cell (before any `FrozenCrate` widening), for exact unused-dependency detection.
    pub(crate) semantic_deps: &'a [[u8; 8]],
    /// The heads its freeze read (head.rs `CellReads::heads`), sorted by their bytes.
    pub(crate) heads: &'a [Want],
    /// The constants' values its store held (head.rs `CellReads::consts`), sorted by key.
    pub(crate) consts: &'a [(LibKey, u128)],
    /// A CLOSED dependency's head (lane H9; engine_seeds.rs `CrateAt::closed`): its record's key
    /// and the names key it is made of. Its reads, heads and constants are then empty: a reader
    /// reads its crate's `WHOLE` cell alone ([`task_reads`]), and the head is valid by its key.
    pub(crate) record: Option<(Key, Key)>,
}

/// One cell in the request's table that did not freeze (lane HF1, module docs): its failure as a
/// function of the cell, owned by [`HeadsOnce`] and reclaimed when `Stage::Heads` ends.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FailedEntry<'a> {
    pub(crate) want: Want,
    /// Its own failure, or the reason it stopped at its direct need.
    pub(crate) cause: Cause,
    /// Its DIRECT need when it failed for a need (front2 tables/head.rs `CellFailure::Needs`);
    /// `None`: it failed by itself.
    pub(crate) needs: Option<Want>,
    /// Its own reads as cells, sorted, each once (as [`Entry::reads`]): its attempts' names reads
    /// and its constants' evaluation's, by owner.
    pub(crate) reads: &'a [CellId],
    /// The heads its last attempt read (its need among them), sorted by their bytes.
    pub(crate) heads: &'a [Want],
}

/// What the table found of a closed dependency head under its key on its first look.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Looked {
    /// A raw head inside the immutable request mounts, checked against its names key and cell.
    Mounted,
    /// Validated payload in the request slab, independent of its store encoding.
    FoundDecoded(SliceRef),
    /// Missing from the snapshot and the mounts visible at this dispatch.
    Absent(u64),
    /// A record that is not the head its key names, or a store that could not read: the phase's
    /// put stops the request by it (rule 3); the cell is frozen meanwhile, never taken.
    Bad(&'static str),
}

/// What one put into the table did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Put {
    /// The first: the entry is the table's.
    Kept,
    /// A second freeze of a cell the table held, of equal bytes: counted (`twice`).
    Twice,
}

/// Computed only after equality fails. Keep the diagnostic independent of the
/// entries' storage so a worker can return it after releasing its shard.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Difference {
    Entry([bool; 10]),
    Cover,
}

impl Difference {
    fn between(held: Entry<'_>, other: Entry<'_>) -> Self {
        let Entry { want, member, bytes, out, reads, blooms, semantic_deps, heads, consts, record } = held;
        Self::Entry([
            want != other.want, member != other.member, bytes != other.bytes, out != other.out,
            reads != other.reads, blooms != other.blooms, semantic_deps != other.semantic_deps,
            heads != other.heads, consts != other.consts, record != other.record,
        ])
    }
}

impl core::fmt::Display for Difference {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let Self::Entry(fields) = self else { return f.write_str("cover") };
        let names = ["want", "member", "bytes", "out", "reads", "blooms", "semantic_deps", "heads", "consts", "record"];
        let mut sep = "";
        for (name, changed) in names.into_iter().zip(fields.iter()) {
            if *changed {
                f.write_str(sep)?;
                f.write_str(name)?;
                sep = ", ";
            }
        }
        Ok(())
    }
}

/// Which write encountered the opposite outcome.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Conflict {
    Put,
    PutFailed,
    MemoFrozen,
    MemoFailed,
}

/// Why a put was refused (rules 18, 21).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum OnceError {
    ShardAllocation(blaze_own::AllocFailure),
    MissingShardRow { table: &'static str, at: usize },
    /// Two freezes disagree on the payload, its meaning, or its dependencies.
    Unequal { cell: Want, difference: Difference },
    /// The table holds [`MOST_CELLS`] cells already.
    Full { cell: Want, most: usize },
    /// Two failures disagree on cause, direct need, reads, or referenced heads.
    UnequalFailure { cell: Want },
    /// One cell put both frozen and failed (lane HF1; rule 21).
    FrozenAndFailed { cell: Want, direction: Conflict, cause: Cause, needs: Option<Want> },
}

impl core::fmt::Display for OnceError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            OnceError::ShardAllocation(why) => write!(f, "cannot append a head shard result: {why}"),
            OnceError::MissingShardRow { table, at } => write!(f, "head shard {table} has no published row at {at}"),
            OnceError::Unequal { cell, difference } => {
                write!(f, "two freezes of its head cell {cell:?} disagree on {difference} (engine_heads_once.rs `HeadsOnce::put`, rule 21, want=")?;
                for byte in want_bytes(*cell) {
                    write!(f, "{byte:02x}")?;
                }
                f.write_str(")")
            }
            OnceError::UnequalFailure { cell } => write!(f, "two failures of its head cell {cell:?} disagree on cause or dependencies (engine_heads_once.rs `HeadsOnce::put_failed`, rule 21)"),
            OnceError::FrozenAndFailed { cell, direction, cause, needs } => {
                let operation = match direction {
                    Conflict::Put => "HeadsOnce::put",
                    Conflict::PutFailed => "HeadsOnce::put_failed",
                    Conflict::MemoFrozen => "ShardMemo::insert(Ok)",
                    Conflict::MemoFailed => "ShardMemo::insert(Err)",
                };
                write!(f, "its head cell {cell:?} was put both frozen and failed (engine_heads_once.rs `{operation}`, rule 21): {}", cause.words)?;
                if let Some(next) = needs {
                    write!(f, " (needs {next:?})")?;
                }
                Ok(())
            }
            OnceError::Full { cell, most } => write!(f, "the request's table of heads holds {most} cells, so {cell:?} is not put (engine_heads_once.rs, front2 seeds.rs `MOST_CELLS`)"),
        }
    }
}

/// The table's rule, or the race test's planted bug.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum OncePlant {
    /// The first kept, an equal second counted, other bytes refused.
    Rule,
    /// PLANTED BUG, for tests only: a second put of other bytes replaces the first, unrefused.
    SecondWins,
    /// PLANTED BUG, for tests only (lane H9): a dependency head put to the store is taken as
    /// held there from the put on, before the commit makes it durable, so the table stops
    /// answering it: a reader is sent to records that do not hold it (it is frozen again, and
    /// after a crash between the put and the commit nothing holds it).
    ForgetAtPut,
}

/// The command's records a dependency head is found in: the store's committed snapshot.
pub(crate) type CommandRecords = Snapshot<SharedAlloc<'static>>;

/// What a head task freezes its heads over (rule 78: the strategy at one seam, [`one_head`]; the
/// engine-seam tests run both and compare the answers).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Sources {
    /// The command's: one source a job over the request's table (module docs).
    Job,
    /// Before (lane RH6's "before" measure): a source, recorders and an evaluator for EACH head,
    /// every head it needs frozen again inside it, and its read list the whole closure's.
    #[cfg(test)]
    Head,
}

/// The request's frozen heads of the Heads stage (module docs). `Sync`: every map only inserts
/// and every count is an atomic. `R`: the records a closed dependency head is found in by key
/// (the command's snapshot; a test's model store).
pub(crate) struct HeadsOnce<R = CommandRecords> {
    /// The finder of closed dependency heads by key (`None`: none is found by key, as before
    /// lane H9; the engine-seam tests without a store).
    deps: Option<DependencyFinder<R>>,
    globals: Option<Globals>,
    mount_epoch: u64,
    /// Independent of the capped lookup cache, so saturation cannot hide a malformed record.
    read_fault: OnceLock<&'static str>,
    /// A lookup is valid for the full dependency key, including the names record.
    looked: blaze_core::SharedMap<Key, OnceLock<Looked>, SharedAlloc<'static>>,
    /// O(1) entry count for `looked` (avoids scanning all 256 `SharedMap` shards per insert).
    looked_count: CachePadded<AtomicUsize>,
    /// Closed dependency heads found under their keys (each once), and frozen here (128B padded, rule 86).
    deps_found: CachePadded<AtomicU32>,
    deps_frozen: CachePadded<AtomicU32>,
    /// Closed dependency cells handed to the immutable shard builder.
    deps_sealed: u32,
    /// The cells the planted [`OncePlant::ForgetAtPut`] stopped answering.
    forgot: blaze_core::SharedSet<[u8; WANT_BYTES], SharedAlloc<'static>>,
    sources: Sources,
    /// Frozen and failed head cells (lane HF1), by their bytes: mutual exclusion is enforced by
    /// one map entry per cell (rule 21).
    cells: blaze_core::SharedMap<[u8; WANT_BYTES], CellOutcome, blaze_own::SharedAlloc<'static>>,
    /// O(1) entry count for frozen `cells` (avoids scanning all 256 `SharedMap` shards on every head put).
    cells_count: CachePadded<AtomicUsize>,
    /// O(1) entry count for failed `cells`.
    failures_count: CachePadded<AtomicUsize>,
    /// Failures published by the job sources (each put, kept or twice), and seconds of equal
    /// words counted.
    failed: CachePadded<AtomicU32>,
    failed_twice: CachePadded<AtomicU32>,
    /// Each constant evaluated, by its key and the unit it was evaluated for.
    consts: blaze_core::SharedSet<([u8; 8], LibKey), blaze_own::SharedAlloc<'static>>,
    heap: &'static blaze_own::Heap,
    /// Owned slice slabs backing all entries, failures, and covers; freed completely on drop.
    bytes_slab: SliceSlab<u8>,
    reads_slab: SliceSlab<CellId>,
    blooms_slab: SliceSlab<(CellId, blaze_engine::ModBloom)>,
    semantic_deps_slab: SliceSlab<[u8; 8]>,
    heads_slab: SliceSlab<Want>,
    consts_slab: SliceSlab<(LibKey, u128)>,
    plant: OncePlant,
    /// Freezes done by the job sources (each put, kept or twice).
    frozen: CachePadded<AtomicU32>,
    twice: CachePadded<AtomicU32>,
    /// Conflicts where equal bytes or causes hid different dependency metadata.
    reads_unequal: CachePadded<AtomicU32>,
    /// Wants lowered by every source of the phase (heads.rs `Store::lowered`).
    lowered: CachePadded<AtomicU64>,
    /// Cells a job source took from the table.
    found: CachePadded<AtomicU32>,
    /// Heads frozen over a source of their own (`alone`): every head under `Sources::Head`,
    /// none under [`Sources::Job`] (lane HF1: the floor 0).
    alone: CachePadded<AtomicU32>,
    /// Constants evaluated (each ask of an evaluator).
    evaluated: CachePadded<AtomicU32>,
    /// Head tasks whose read list was kept, the cells in all of them, the most in one: the
    /// memory the reader index is built from (coordinator, 2026-11-18: 892 MB in 1,408 lists).
    read_lists: CachePadded<AtomicU32>,
    read_cells: CachePadded<AtomicU64>,
    read_most: CachePadded<AtomicU32>,
    /// Each dependency head's [`Cover`], made on its first read by a head task ([`cover`]).
    covers: blaze_core::SharedMap<[u8; WANT_BYTES], StoredCover, blaze_own::SharedAlloc<'static>>,
    /// O(1) entry count for `covers` (avoids scanning all 256 `SharedMap` shards per cover put).
    covers_count: CachePadded<AtomicUsize>,
    /// Published cell counts and retained frozen payload bytes, including decoded records.
    members: CachePadded<AtomicU32>,
    dependencies: CachePadded<AtomicU32>,
    bytes_held: CachePadded<AtomicU64>,
    /// Two covers of one dependency head made with other cells (a fact of the walk: never, as
    /// a cover is a function of the table's entries, which only insert).
    covers_unequal: CachePadded<AtomicU32>,
    /// Only the coordinator appends during shard commit. Direct concurrent puts (including
    /// the model store) use the same collector. No flight guard is held during publication.
    pending_closed: Lock<Vec<(Key, Key, SliceRef), SharedAlloc<'static>>>,
    flights: Vec<CachePadded<FlightShard>, SharedAlloc<'static>>,
    next_flight_token: CachePadded<AtomicU64>,
    flight_waits: CachePadded<AtomicU32>,
    flight_timeouts: CachePadded<AtomicU32>,
    /// Unified auxiliary request caches: per-unit evaluated constants (`AuxKey::Const`), cross-unit
    /// closed-dep constant bits (`AuxKey::ClosedConst`), and on-demand framed member impl tables
    /// (`AuxKey::MemberImpl`, stored 16-byte aligned in `aligned_impl_slab`).
    aux: blaze_core::SharedMap<AuxKey, AuxVal, SharedAlloc<'static>>,
    const_cache_count: CachePadded<AtomicUsize>,
    const_reads_slab: SliceSlab<TableRead>,
    closed_const_count: CachePadded<AtomicUsize>,
    const_hits: CachePadded<AtomicU32>,
    const_waits: CachePadded<AtomicU32>,
    const_eval_ns: CachePadded<AtomicU64>,
    dep_freeze_ns: CachePadded<AtomicU64>,
    member_impl_tables_count: CachePadded<AtomicUsize>,
    aligned_impl_slab: SliceSlab<u128>,
    member_defines_slab: SliceSlab<(blaze_drive::cells::Cell, ContentId)>,
}

/// What a read of a DEPENDENCY's head is, for a head task (lane H8; rule 77): the `WHOLE` cell
/// of each crate's names record the head and every head it read, transitively, were frozen
/// from ([`coarse`]), sorted, each once. A dependency's head is a function of the names of the
/// crates its crate depends on (its key holds its crate's key, which hashes its dependencies'
/// keys; head.rs `freeze_seeded`), and each of their `WHOLE` cells moves when any of its cells
/// does, so the cover proves what the walk through every head's own reads proved, at the grain
/// of crates: a coarse proof covering all under it. A dependency never changes in an edit loop,
/// so the coarse grain costs no rerun there. `members`: the heads of MEMBER crates the walk met
/// (a dependency that depends on a member, rare): the reader places and follows each as its
/// own (`task_reads`), and such a cover is not kept (its placing is the reader's).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Cover<'a> {
    pub(crate) cells: &'a [CellId],
    pub(crate) members: &'a [Want],
}

/// The most heads one dependency head's cover walks (rule 18): past it the reading task fails
/// by name. `core` and `std`'s heads reach a few thousand each.
pub(crate) const MOST_COVER_HEADS: usize = 1 << 18;

/// A names read of a head task, at the grain it is kept (lane H8): a cell of a DEPENDENCY's
/// names record (a crate that is none of `members`, the member crates' scope names, sorted) is
/// its record's `WHOLE`; a member's stays its cell. Before it, every head task that read a head
/// of `core` or `std` kept each of their names cells its freeze and its heads' freezes read,
/// transitively: about ten thousand cells a task, on tempo's 20,183 head tasks the bulk of the
/// stage's 46.6 GB (each list kept in the task's result, again in its units' union, again in its
/// row; the coordinator's 2026-11-18 measure: 892 MB in 1,408 lists).
pub(crate) fn coarse(members: &[Name], id: CellId) -> CellId {
    if id.of.kind == blaze_drive::Kind::CrateScope && id.cell != WHOLE && members.binary_search(&id.of).is_err() {
        CellId { of: id.of, cell: WHOLE }
    } else {
        id
    }
}

/// The table's counts, for the profile and `Checked` (rule 53).
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub(crate) struct OnceCounts {
    /// Distinct cells frozen this request (the table's entries): the floor of `frozen`.
    pub(crate) cells: u32,
    pub(crate) frozen: u32,
    pub(crate) lowered: u64,
    pub(crate) found: u32,
    pub(crate) twice: u32,
    pub(crate) reads_unequal: u32,
    pub(crate) alone: u32,
    /// Distinct cells failed this request (the table's failed entries, lane HF1): the floor of
    /// `failed`, failures published; `failed_twice` of them a second of equal words (a race).
    /// The floor of every cell's work: `frozen + failed = cells + failed_cells + twice +
    /// failed_twice`, each distinct cell frozen or failed once.
    pub(crate) failed_cells: u32,
    pub(crate) failed: u32,
    pub(crate) failed_twice: u32,
    /// Distinct (unit, constant) evaluated: the floor of `evaluated`.
    pub(crate) consts: u32,
    pub(crate) evaluated: u32,
    /// Head tasks' read lists kept, and their cells (each list each cell once): the mean is
    /// `read_cells / read_lists`.
    pub(crate) read_lists: u32,
    pub(crate) read_cells: u64,
    pub(crate) read_most: u32,
    /// Entries of a member's head, of a dependency's (`members + dependencies = cells`).
    pub(crate) members: u32,
    pub(crate) dependencies: u32,
    /// The frozen bytes the table holds (each entry's once).
    pub(crate) bytes_held: u64,
    /// Dependency covers kept, and covers made twice with other cells.
    pub(crate) covers: u32,
    pub(crate) covers_unequal: u32,
    /// Closed dependency heads found under their keys, and frozen in this request (lane H9; the
    /// floor of `deps_frozen` is 0 once a machine has run the workspace).
    pub(crate) deps_found: u32,
    pub(crate) deps_frozen: u32,
    /// Dependency heads handed to the request's immutable shards.
    pub(crate) deps_sealed: u32,
    /// Constant cache hits and singleflight waits (`OnceConsts`).
    pub(crate) const_hits: u32,
    pub(crate) const_waits: u32,
    /// Cumulative worker thread nanoseconds spent in `OnceConsts::eval` misses and closed-dep head
    /// freezes (rule 88).
    pub(crate) const_eval_ns: u64,
    pub(crate) dep_freeze_ns: u64,
    /// Member impl table singleflight waits and bounded-wait timeouts (rule 18).
    pub(crate) flight_waits: u32,
    pub(crate) flight_timeouts: u32,
}

impl OnceCounts {
    /// The mean cells of a head task's read list, rounded down; 0 with no list.
    pub(crate) fn read_mean(&self) -> u64 {
        self.read_cells.checked_div(u64::from(self.read_lists)).unwrap_or(0)
    }
}

impl HeadsOnce {
    /// An empty table over `heap`, finding no dependency head by key until
    /// [`HeadsOnce::find_dependencies`]. All slice storage is freed when this table drops.
    pub(crate) fn new(heap: &'static blaze_own::Heap, plant: OncePlant, sources: Sources) -> HeadsOnce {
        HeadsOnce::empty(heap, plant, sources)
    }

    /// Lend this wave's new cells to the request mounts. The slab still answers subsequent
    /// waves, and the coordinator only writes the grouped shards at answer commit.
    pub(crate) fn seal_dependencies(&mut self, globals: &mut Globals) -> Result<(), CliError> {
        if let Some(&what) = self.read_fault.get() {
            return Err(CliError::Text { what });
        }
        let pending = self.pending_puts(self.heap.alloc());
        if !pending.is_empty() {
            if pending.windows(2).any(|pair| matches!(pair, [a, b] if a.0 == b.0)) {
                return Err(CliError::Text { what: "two closed dependency heads disagree under one key" });
            }
            globals.seal(&pending)?;
            let count = u32::try_from(pending.len()).unwrap_or(u32::MAX);
            drop(pending);
            self.deps_sealed = self.deps_sealed.saturating_add(count);
            self.pending_closed.lock().clear();
        }
        Ok(())
    }
}

impl<R: HeadRecords> HeadsOnce<R> {
    /// A bad dependency record looks like a miss to KnownHeads. Its replacement
    /// and any failures derived from it must never leave the worker's memo.
    pub(crate) fn dependency_fault(&self) -> Option<&'static str> {
        self.read_fault.get().copied()
    }

    /// [`HeadsOnce::new`] over any records (a test's model store).
    pub(crate) fn empty(heap: &'static blaze_own::Heap, plant: OncePlant, sources: Sources) -> HeadsOnce<R> {
        let shared = heap.shared();
        let mut flights = Vec::with_capacity_in(FLIGHT_SHARDS, shared);
        for _ in 0..FLIGHT_SHARDS {
            flights.push(CachePadded::new(FlightShard {
                entries: Lock::new("engine.heads singleflight shard", Vec::new_in(shared)),
                signal: Signal::new("engine.heads singleflight wait"),
            }));
        }
        HeadsOnce {
            deps: None,
            globals: None,
            mount_epoch: 0,
            read_fault: OnceLock::new(),
            looked: blaze_core::SharedMap::new_in("engine.dependency heads looked up by key", shared),
            looked_count: CachePadded::new(AtomicUsize::new(0)),
            deps_found: CachePadded::new(AtomicU32::new(0)),
            deps_frozen: CachePadded::new(AtomicU32::new(0)),
            deps_sealed: 0,
            forgot: blaze_core::SharedSet::new_in("engine.dependency heads forgotten at their put (planted)", shared),
            sources,
            cells: blaze_core::SharedMap::new_in("engine.heads frozen or failed once a request, with their reads", shared),
            cells_count: CachePadded::new(AtomicUsize::new(0)),
            failures_count: CachePadded::new(AtomicUsize::new(0)),
            failed: CachePadded::new(AtomicU32::new(0)),
            failed_twice: CachePadded::new(AtomicU32::new(0)),
            consts: blaze_core::SharedSet::new_in("engine.head constants evaluated, by unit", shared),
            heap,
            bytes_slab: SliceSlab::new(shared),
            reads_slab: SliceSlab::new(shared),
            blooms_slab: SliceSlab::new(shared),
            semantic_deps_slab: SliceSlab::new(shared),
            heads_slab: SliceSlab::new(shared),
            consts_slab: SliceSlab::new(shared),
            plant,
            frozen: CachePadded::new(AtomicU32::new(0)),
            twice: CachePadded::new(AtomicU32::new(0)),
            reads_unequal: CachePadded::new(AtomicU32::new(0)),
            lowered: CachePadded::new(AtomicU64::new(0)),
            found: CachePadded::new(AtomicU32::new(0)),
            alone: CachePadded::new(AtomicU32::new(0)),
            evaluated: CachePadded::new(AtomicU32::new(0)),
            read_lists: CachePadded::new(AtomicU32::new(0)),
            read_cells: CachePadded::new(AtomicU64::new(0)),
            read_most: CachePadded::new(AtomicU32::new(0)),
            covers: blaze_core::SharedMap::new_in("engine.dependency heads' covers, by cell", shared),
            covers_count: CachePadded::new(AtomicUsize::new(0)),
            members: CachePadded::new(AtomicU32::new(0)),
            dependencies: CachePadded::new(AtomicU32::new(0)),
            bytes_held: CachePadded::new(AtomicU64::new(0)),
            covers_unequal: CachePadded::new(AtomicU32::new(0)),
            pending_closed: Lock::new("engine.heads closed dependencies to seal", Vec::new_in(shared)),
            flights,
            next_flight_token: CachePadded::new(AtomicU64::new(0)),
            flight_waits: CachePadded::new(AtomicU32::new(0)),
            flight_timeouts: CachePadded::new(AtomicU32::new(0)),
            aux: blaze_core::SharedMap::new_in("engine.heads auxiliary caches (consts + member impl tables)", shared),
            const_cache_count: CachePadded::new(AtomicUsize::new(0)),
            const_reads_slab: SliceSlab::new(shared),
            closed_const_count: CachePadded::new(AtomicUsize::new(0)),
            const_hits: CachePadded::new(AtomicU32::new(0)),
            const_waits: CachePadded::new(AtomicU32::new(0)),
            const_eval_ns: CachePadded::new(AtomicU64::new(0)),
            dep_freeze_ns: CachePadded::new(AtomicU64::new(0)),
            member_impl_tables_count: CachePadded::new(AtomicUsize::new(0)),
            aligned_impl_slab: SliceSlab::new(shared),
            member_defines_slab: SliceSlab::new(shared),
        }
    }

    fn view_entry(&self, stored: StoredEntry) -> Entry<'_> {
        Entry {
            want: stored.want,
            member: stored.member,
            bytes: self.bytes_slab.get(stored.bytes),
            out: stored.out,
            reads: self.reads_slab.get(stored.reads),
            blooms: self.blooms_slab.get(stored.blooms),
            semantic_deps: self.semantic_deps_slab.get(stored.semantic_deps),
            heads: self.heads_slab.get(stored.heads),
            consts: self.consts_slab.get(stored.consts),
            record: stored.record,
        }
    }

    fn view_failed(&self, stored: StoredFailedEntry) -> FailedEntry<'_> {
        FailedEntry {
            want: stored.want,
            cause: stored.cause,
            needs: stored.needs,
            reads: self.reads_slab.get(stored.reads),
            heads: self.heads_slab.get(stored.heads),
        }
    }

    fn view_cover(&self, stored: StoredCover) -> Cover<'_> {
        Cover {
            cells: self.reads_slab.get(stored.cells),
            members: self.heads_slab.get(stored.members),
        }
    }

    fn store_entry(&self, entry: Entry<'_>) -> Result<StoredEntry, OnceError> {
        let full = || OnceError::Full { cell: entry.want, most: MOST_CELLS };
        let shard = shard_of_want(entry.want);
        Ok(StoredEntry {
            want: entry.want,
            member: entry.member,
            bytes: self.bytes_slab.push(shard, entry.bytes).ok_or_else(full)?,
            out: entry.out,
            reads: self.reads_slab.push(shard, entry.reads).ok_or_else(full)?,
            blooms: self.blooms_slab.push(shard, entry.blooms).ok_or_else(full)?,
            semantic_deps: self.semantic_deps_slab.push(shard, entry.semantic_deps).ok_or_else(full)?,
            heads: self.heads_slab.push(shard, entry.heads).ok_or_else(full)?,
            consts: self.consts_slab.push(shard, entry.consts).ok_or_else(full)?,
            record: entry.record,
        })
    }

    fn store_failed(&self, entry: FailedEntry<'_>) -> Result<StoredFailedEntry, OnceError> {
        let full = || OnceError::Full { cell: entry.want, most: MOST_CELLS };
        let shard = shard_of_want(entry.want);
        Ok(StoredFailedEntry {
            want: entry.want,
            cause: entry.cause,
            needs: entry.needs,
            reads: self.reads_slab.push(shard, entry.reads).ok_or_else(full)?,
            heads: self.heads_slab.push(shard, entry.heads).ok_or_else(full)?,
        })
    }

    fn store_cover(&self, cell: Want, made: Cover<'_>) -> Result<StoredCover, OnceError> {
        let full = || OnceError::Full { cell, most: MOST_CELLS };
        let shard = shard_of_want(cell);
        Ok(StoredCover {
            cells: self.reads_slab.push(shard, made.cells).ok_or_else(full)?,
            members: self.heads_slab.push(shard, made.members).ok_or_else(full)?,
        })
    }

    /// Dependency head `cell`'s cover, when a head task made it.
    pub(crate) fn cover_of(&self, cell: Want) -> Option<Cover<'_>> {
        self.covers.pin().get(&want_bytes(cell)).copied().map(|stored| self.view_cover(stored))
    }

    /// `made`, one worker's cover of dependency head `cell`: the first kept (a second of other
    /// cells counted, never kept: the first is what readers took); the cover readers take.
    /// Past [`MOST_CELLS`] covers (one a dependency entry at most, so never before the entries'
    /// own cap) a typed refusal (rule 18).
    pub(crate) fn put_cover(&self, cell: Want, made: Cover<'_>) -> Result<Cover<'_>, OnceError> {
        let covers = self.covers.pin();
        if self.covers_count.load(Ordering::Relaxed) >= MOST_CELLS {
            return Err(OnceError::Full { cell, most: MOST_CELLS });
        }
        let stored = self.store_cover(cell, made)?;
        match covers.try_insert(want_bytes(cell), stored) {
            Ok(_) => {
                self.covers_count.fetch_add(1, Ordering::Relaxed);
                Ok(self.view_cover(stored))
            }
            Err(occupied) => {
                let held = self.view_cover(*occupied.current);
                if held != made {
                    self.covers_unequal.fetch_add(1, Ordering::Relaxed);
                    // PLANTED BUG (tests only): the second cover replaces the first.
                    if self.plant == OncePlant::SecondWins {
                        self.covers.pin().insert(want_bytes(cell), stored);
                        return Ok(self.view_cover(stored));
                    }
                }
                Ok(held)
            }
        }
    }

    /// One task under one unit. Both strategies hand the merge this same sorted, distinct list.
    pub(crate) fn read_list(&self, reads: &[CellId]) {
        let cells = u32::try_from(reads.len()).unwrap_or(u32::MAX);
        self.read_lists.fetch_add(1, Ordering::Relaxed);
        self.read_cells.fetch_add(u64::from(cells), Ordering::Relaxed);
        self.read_most.fetch_max(cells, Ordering::Relaxed);
    }

    /// Cell `cell`'s entry, when some worker put it.
    pub(crate) fn look(&self, cell: Want) -> Option<Entry<'_>> {
        match self.cells.pin().get(&want_bytes(cell)).copied() {
            Some(CellOutcome::Frozen(stored)) => Some(self.view_entry(stored)),
            Some(CellOutcome::Failed(_)) | None => None,
        }
    }

    /// Keep the first freeze. Only an identical payload and metadata count as a duplicate.
    /// Both the initial lookup and a lost insert race use the same comparison.
    pub(crate) fn put(&self, entry: Entry<'_>) -> Result<Put, OnceError> {
        let key = want_bytes(entry.want);
        let cells = self.cells.pin();
        match cells.get(&key).copied() {
            Some(CellOutcome::Failed(held)) => return Err(OnceError::FrozenAndFailed {
                cell: entry.want, direction: Conflict::Put, cause: held.cause, needs: held.needs,
            }),
            Some(CellOutcome::Frozen(held)) => return self.again(held, entry),
            None => {}
        }
        if self.cells_count.load(Ordering::Relaxed) >= MOST_CELLS {
            return Err(OnceError::Full { cell: entry.want, most: MOST_CELLS });
        }
        let stored = self.store_entry(entry)?;
        match cells.try_insert(key, CellOutcome::Frozen(stored)) {
            Ok(_) => {
                if let Some((record, names)) = stored.record {
                    self.pending_closed.lock().push((record, names, stored.bytes));
                }
                self.cells_count.fetch_add(1, Ordering::Relaxed);
                match entry.member {
                    true => self.members.fetch_add(1, Ordering::Relaxed),
                    false => self.dependencies.fetch_add(1, Ordering::Relaxed),
                };
                self.bytes_held.fetch_add(u64::try_from(entry.bytes.len()).unwrap_or(u64::MAX), Ordering::Relaxed);
                Ok(Put::Kept)
            }
            Err(occupied) => match *occupied.current {
                CellOutcome::Frozen(held) => self.again(held, entry),
                CellOutcome::Failed(held) => Err(OnceError::FrozenAndFailed {
                    cell: entry.want, direction: Conflict::Put, cause: held.cause, needs: held.needs,
                }),
            },
        }
    }

    /// One more freeze of a cell the table holds as `held`.
    fn again(&self, held: StoredEntry, entry: Entry<'_>) -> Result<Put, OnceError> {
        let held = self.view_entry(held);
        if held != entry {
            if self.plant == OncePlant::SecondWins {
                let stored = self.store_entry(entry)?;
                self.cells.pin().insert(want_bytes(entry.want), CellOutcome::Frozen(stored));
                return Ok(Put::Kept);
            }
            if held.bytes == entry.bytes {
                self.reads_unequal.fetch_add(1, Ordering::Relaxed);
            }
            return Err(OnceError::Unequal { cell: entry.want, difference: Difference::between(held, entry) });
        }
        self.twice.fetch_add(1, Ordering::Relaxed);
        Ok(Put::Twice)
    }

    /// Cell `cell`'s failed entry, when some worker put it failed (lane HF1).
    pub(crate) fn look_failed(&self, cell: Want) -> Option<FailedEntry<'_>> {
        match self.cells.pin().get(&want_bytes(cell)).copied() {
            Some(CellOutcome::Failed(stored)) => Some(self.view_failed(stored)),
            Some(CellOutcome::Frozen(_)) | None => None,
        }
    }

    /// Cell `cell`'s own reads and the heads it read, frozen or failed: what a reader of it
    /// follows ([`reads_from`], [`cover`]).
    fn read_of(&self, cell: Want) -> Option<(&[CellId], &[Want])> {
        if let Some(entry) = self.look(cell) {
            return Some((entry.reads, entry.heads));
        }
        self.look_failed(cell).map(|failed| (failed.reads, failed.heads))
    }

    /// Keep the first failure. A duplicate must agree on its dependencies as well as its
    /// cause. A frozen result for the same cell always conflicts.
    pub(crate) fn put_failed(&self, entry: FailedEntry<'_>) -> Result<Put, OnceError> {
        let key = want_bytes(entry.want);
        self.failed.fetch_add(1, Ordering::Relaxed);
        let cells = self.cells.pin();
        match cells.get(&key).copied() {
            Some(CellOutcome::Frozen(_)) => return Err(OnceError::FrozenAndFailed {
                cell: entry.want, direction: Conflict::PutFailed, cause: entry.cause, needs: entry.needs,
            }),
            Some(CellOutcome::Failed(held)) => return self.failed_again(held, entry),
            None => {}
        }
        if self.failures_count.load(Ordering::Relaxed) >= MOST_CELLS {
            return Err(OnceError::Full { cell: entry.want, most: MOST_CELLS });
        }
        let stored = self.store_failed(entry)?;
        match cells.try_insert(key, CellOutcome::Failed(stored)) {
            Ok(_) => {
                self.failures_count.fetch_add(1, Ordering::Relaxed);
                Ok(Put::Kept)
            }
            Err(occupied) => match *occupied.current {
                CellOutcome::Failed(held) => self.failed_again(held, entry),
                CellOutcome::Frozen(_) => Err(OnceError::FrozenAndFailed {
                    cell: entry.want, direction: Conflict::PutFailed, cause: entry.cause, needs: entry.needs,
                }),
            },
        }
    }

    /// One more failure of a cell the table holds failed as `held`.
    fn failed_again(&self, held: StoredFailedEntry, entry: FailedEntry<'_>) -> Result<Put, OnceError> {
        let held = self.view_failed(held);
        if held != entry {
            if held.cause == entry.cause && held.needs == entry.needs {
                self.reads_unequal.fetch_add(1, Ordering::Relaxed);
            }
            return Err(OnceError::UnequalFailure { cell: entry.want });
        }
        self.failed_twice.fetch_add(1, Ordering::Relaxed);
        Ok(Put::Twice)
    }

    /// The counts so far.
    pub(crate) fn counts(&self) -> OnceCounts {
        let mut frozen_cells = 0usize;
        let mut failed_cells = 0usize;
        for (_, outcome) in self.cells.pin().iter() {
            match outcome {
                CellOutcome::Frozen(_) => frozen_cells += 1,
                CellOutcome::Failed(_) => failed_cells += 1,
            }
        }
        OnceCounts {
            cells: u32::try_from(frozen_cells).unwrap_or(u32::MAX),
            frozen: self.frozen.load(Ordering::Relaxed),
            lowered: self.lowered.load(Ordering::Relaxed),
            found: self.found.load(Ordering::Relaxed),
            twice: self.twice.load(Ordering::Relaxed),
            reads_unequal: self.reads_unequal.load(Ordering::Relaxed),
            alone: self.alone.load(Ordering::Relaxed),
            failed_cells: u32::try_from(failed_cells).unwrap_or(u32::MAX),
            failed: self.failed.load(Ordering::Relaxed),
            failed_twice: self.failed_twice.load(Ordering::Relaxed),
            consts: u32::try_from(self.consts.len()).unwrap_or(u32::MAX),
            evaluated: self.evaluated.load(Ordering::Relaxed),
            read_lists: self.read_lists.load(Ordering::Relaxed),
            read_cells: self.read_cells.load(Ordering::Relaxed),
            read_most: self.read_most.load(Ordering::Relaxed),
            members: self.members.load(Ordering::Relaxed),
            dependencies: self.dependencies.load(Ordering::Relaxed),
            bytes_held: self.bytes_held.load(Ordering::Relaxed),
            covers: u32::try_from(self.covers.len()).unwrap_or(u32::MAX),
            covers_unequal: self.covers_unequal.load(Ordering::Relaxed),
            deps_found: self.deps_found.load(Ordering::Relaxed),
            deps_frozen: self.deps_frozen.load(Ordering::Relaxed),
            deps_sealed: self.deps_sealed,
            const_hits: self.const_hits.load(Ordering::Relaxed),
            const_waits: self.const_waits.load(Ordering::Relaxed),
            const_eval_ns: self.const_eval_ns.load(Ordering::Relaxed),
            dep_freeze_ns: self.dep_freeze_ns.load(Ordering::Relaxed),
            flight_waits: self.flight_waits.load(Ordering::Relaxed),
            flight_timeouts: self.flight_timeouts.load(Ordering::Relaxed),
        }
    }

    /// Whether `prefix` belongs to a closed dependency crate according to `self.deps`.
    pub(crate) fn is_closed_prefix(&self, prefix: [u8; 8]) -> bool {
        let mut bytes = [0u8; 32];
        bytes[..8].copy_from_slice(&prefix);
        matches!(self.keyed(Want::Head(LibKey(ContentId(bytes)))), Keyed::Closed { .. })
    }

    fn look_const(&self, unit: [u8; 8], c: LibKey) -> Option<(ConstAnswer, &[TableRead])> {
        let AuxVal::Const(stored) = self.aux.pin().get(&AuxKey::Const(unit, c)).copied()? else {
            return None;
        };
        Some((stored.answer, self.const_reads_slab.get(stored.reads)))
    }

    fn look_closed_const(&self, c: LibKey) -> Option<ConstAnswer> {
        match self.aux.pin().get(&AuxKey::ClosedConst(c)).copied() {
            Some(AuxVal::ClosedConst(answer)) => Some(answer),
            Some(AuxVal::Const(_) | AuxVal::MemberImpl(_)) | None => None,
        }
    }

    fn put_const(&self, unit: [u8; 8], c: LibKey, answer: ConstAnswer, reads: &[TableRead], c_is_closed: bool) {
        if c_is_closed && self.closed_const_count.load(Ordering::Relaxed) < MOST_CELLS {
            if self.aux.pin().try_insert(AuxKey::ClosedConst(c), AuxVal::ClosedConst(answer)).is_ok() {
                self.closed_const_count.fetch_add(1, Ordering::Relaxed);
            }
        }
        if self.const_cache_count.load(Ordering::Relaxed) < MOST_CELLS {
            let hint = shard_of_const_key(unit, c);
            if let Some(reads_ref) = self.const_reads_slab.push(hint, reads) {
                if self.aux.pin().try_insert(AuxKey::Const(unit, c), AuxVal::Const(StoredConst { answer, reads: reads_ref })).is_ok() {
                    self.const_cache_count.fetch_add(1, Ordering::Relaxed);
                }
            }
        }
    }

    fn record_const_hit(&self) {
        self.const_hits.fetch_add(1, Ordering::Relaxed);
    }

    fn add_const_eval_ns(&self, ns: u64) {
        self.const_eval_ns.fetch_add(ns, Ordering::Relaxed);
    }

    fn add_dep_freeze_ns(&self, ns: u64) {
        self.dep_freeze_ns.fetch_add(ns, Ordering::Relaxed);
    }

    /// Acquires a singleflight slot for `flight_key` or waits for an in-flight peer (bounded by
    /// [`FLIGHT_WAIT_TIMEOUT`], rule 18). Returns `Ok(guard)` when this caller should evaluate
    /// (with `None` if the shard hit its cap), or `Err(())` if a peer finished and callers should
    /// re-check the cache.
    fn acquire_const_flight(&self, flight_key: ([u8; 8], LibKey)) -> Result<Option<ConstFlightGuard<'_, R>>, ()> {
        let key = FlightKey::Const(flight_key);
        let shard_idx = usize::try_from(shard_of_const_key(flight_key.0, flight_key.1)).unwrap_or(0) & (FLIGHT_SHARDS - 1);
        let Some(shard) = self.flights.get(shard_idx) else {
            return Ok(None);
        };
        let mut guard = shard.entries.lock();
        if let Some(in_flight) = guard.iter().find(|e| e.key == key).copied() {
            self.const_waits.fetch_add(1, Ordering::Relaxed);
            let target_tok = in_flight.token;
            let _timed_out = shard.signal.wait_while_for(
                &mut guard,
                |entries| entries.iter().any(|e| e.key == key && e.token == target_tok),
                FLIGHT_WAIT_TIMEOUT,
            );
            drop(guard);
            return Err(());
        }
        if guard.len() >= MOST_IN_FLIGHT_PER_SHARD {
            drop(guard);
            return Ok(None);
        }
        let token = self.next_flight_token.fetch_add(1, Ordering::Relaxed).wrapping_add(1);
        guard.push(InFlightEntry { key, token });
        drop(guard);
        Ok(Some(ConstFlightGuard { once: self, key: flight_key, token }))
    }

    fn release_const_flight(&self, flight_key: ([u8; 8], LibKey), token: u64) {
        let key = FlightKey::Const(flight_key);
        let shard_idx = usize::try_from(shard_of_const_key(flight_key.0, flight_key.1)).unwrap_or(0) & (FLIGHT_SHARDS - 1);
        let Some(shard) = self.flights.get(shard_idx) else {
            return;
        };
        let mut guard = shard.entries.lock();
        if let Some(pos) = guard.iter().position(|e| e.key == key && e.token == token) {
            guard.remove_swap(pos);
            shard.signal.notify_all();
        }
    }

    fn acquire_member_impl_flight(&self, krate: CrateItemKey) -> Result<Option<MemberImplFlightGuard<'_, R>>, ()> {
        let key = FlightKey::MemberImpl(krate);
        let shard_idx = usize::try_from(shard_of_crate_key(krate)).unwrap_or(0) & (FLIGHT_SHARDS - 1);
        let Some(shard) = self.flights.get(shard_idx) else {
            return Ok(None);
        };
        let mut guard = shard.entries.lock();
        if let Some(in_flight) = guard.iter().find(|e| e.key == key).copied() {
            self.flight_waits.fetch_add(1, Ordering::Relaxed);
            let target_tok = in_flight.token;
            let timed_out = shard.signal.wait_while_for(
                &mut guard,
                |entries| entries.iter().any(|e| e.key == key && e.token == target_tok),
                FLIGHT_WAIT_TIMEOUT,
            );
            if timed_out {
                self.flight_timeouts.fetch_add(1, Ordering::Relaxed);
            }
            drop(guard);
            return Err(());
        }
        if guard.len() >= MOST_IN_FLIGHT_PER_SHARD {
            drop(guard);
            return Ok(None);
        }
        let token = self.next_flight_token.fetch_add(1, Ordering::Relaxed).wrapping_add(1);
        guard.push(InFlightEntry { key, token });
        drop(guard);
        Ok(Some(MemberImplFlightGuard { once: self, krate, token }))
    }

    fn release_member_impl_flight(&self, krate: CrateItemKey, token: u64) {
        let key = FlightKey::MemberImpl(krate);
        let shard_idx = usize::try_from(shard_of_crate_key(krate)).unwrap_or(0) & (FLIGHT_SHARDS - 1);
        let Some(shard) = self.flights.get(shard_idx) else {
            return;
        };
        let mut guard = shard.entries.lock();
        if let Some(pos) = guard.iter().position(|e| e.key == key && e.token == token) {
            guard.remove_swap(pos);
            shard.signal.notify_all();
        }
    }

    /// Lazily populates 16-byte aligned framed impl tables for every crate in `records` not yet on
    /// `shelf` (e.g. member crates whose `ImplBucket` tasks run after `HeadsSplit`) so
    /// `TableSet::paged(shelf, self, ...)` can answer `Buckets::admit_tables` inside `OnceConsts`
    /// without hitting `NoTables` or re-parsing unfiled impls across `core`/`std`/deps.
    /// Per-crate singleflight eliminates N-worker duplicate `impl_tables_task` builds, and the
    /// stored metadata (`out`, `defines`, `reads`, `framed`) is reused by `tables_of`.
    fn ensure_member_tables<'n>(
        &self,
        records: &'n Records<'n>,
        shelf: &ImplShelf,
        alloc: Alloc<'static>,
        refusal: impl Fn() -> Option<&'static str>,
    ) -> bool {
        let count = NamesSource::crate_count(records);
        for ci in 0..count {
            let Some(krate) = NamesSource::crate_key(records, ci) else {
                return false;
            };
            if shelf.holds(krate) {
                continue;
            }
            if self.aux.pin().get(&AuxKey::MemberImpl(krate)).is_some() {
                continue;
            }
            let mut claimed: Option<Option<MemberImplFlightGuard<'_, R>>> = None;
            let mut already_built = false;
            for _ in 0..2 {
                if shelf.holds(krate) || self.aux.pin().get(&AuxKey::MemberImpl(krate)).is_some() {
                    already_built = true;
                    break;
                }
                match self.acquire_member_impl_flight(krate) {
                    Ok(guard) => {
                        claimed = Some(guard);
                        break;
                    }
                    Err(()) => continue,
                }
            }
            if already_built || shelf.holds(krate) || self.aux.pin().get(&AuxKey::MemberImpl(krate)).is_some() {
                continue;
            }
            let _flight_guard = claimed;
            if self.member_impl_tables_count.load(Ordering::Relaxed) >= MOST_MEMBER_IMPL_TABLES {
                return false;
            }
            let mut rows = with alloc = alloc { Scratch::new() };
            if !NamesSource::each_impl_row(records, ci, &mut |row| with alloc = alloc { rows.push(row) }) {
                return false;
            }
            let done = impl_tables_task(records, ci, &rows, alloc);
            // This cache is shared before shard merge. A failed source lookup
            // can otherwise publish an apparently complete but partial table.
            if refusal().is_some() || done.failed.is_some() || done.name != impl_tables_name(krate) {
                return false;
            }
            let Some(tables) = done.records.as_ref() else {
                return false;
            };
            let row_idx = blaze_ladder::front2::buckets::ImplTables::row_index_of(tables, &rows, alloc);
            let raw = blaze_ladder::front2::buckets::ImplTables::framed_with_rows(tables, &row_idx, alloc);
            if raw.len() % 16 != 0 {
                return false;
            }
            let mut words: Vec<u128, SharedAlloc<'static>> = Vec::with_capacity_in(raw.len() / 16, self.heap.shared());
            for chunk in raw.chunks_exact(16) {
                let mut buf = [0u8; 16];
                buf.copy_from_slice(chunk);
                words.push(u128::from_ne_bytes(buf));
            }
            if check_framed(krate, bytes_of_slice(&words)).is_err() {
                return false;
            }
            let hint = shard_of_crate_key(krate);
            let Some(slice_ref) = self.aligned_impl_slab.push_vec(hint, words) else {
                return false;
            };
            let Some(defines_ref) = self.member_defines_slab.push(hint, done.defines.as_slice()) else {
                return false;
            };
            let Some(reads_ref) = self.const_reads_slab.push(hint, done.reads.as_slice()) else {
                return false;
            };
            let stored = StoredMemberImpl { framed: slice_ref, out: done.out, defines: defines_ref, reads: reads_ref };
            if self.aux.pin().try_insert(AuxKey::MemberImpl(krate), AuxVal::MemberImpl(stored)).is_ok() {
                self.member_impl_tables_count.fetch_add(1, Ordering::Relaxed);
            }
        }
        true
    }

    /// Returns the framed impl table bytes, digest, defines, and recorded `TableRead`s for `krate`
    /// if [`ensure_member_tables`] already built them during `HeadsSplit`, so `tables_of` reuses
    /// them directly instead of rebuilding `impl_tables_task` a second time.
    pub(crate) fn member_impl(&self, krate: CrateItemKey) -> Option<(&[u8], ContentId, &[(blaze_drive::cells::Cell, ContentId)], &[TableRead])> {
        let AuxVal::MemberImpl(stored) = self.aux.pin().get(&AuxKey::MemberImpl(krate)).copied()? else {
            return None;
        };
        let words = self.aligned_impl_slab.get(stored.framed);
        Some((
            bytes_of_slice(words),
            stored.out,
            self.member_defines_slab.get(stored.defines),
            self.const_reads_slab.get(stored.reads),
        ))
    }

    /// One job source's counts, when its job is done (engine_heads.rs `heads_of`).
    pub(crate) fn job_done(&self, lowered: u32, taken: u32) {
        self.lowered.fetch_add(u64::from(lowered), Ordering::Relaxed);
        self.found.fetch_add(taken, Ordering::Relaxed);
    }

    /// Constant `c` asked of an evaluator for unit `unit`.
    fn evaluated_one(&self, c: LibKey, unit: [u8; 8]) {
        self.evaluated.fetch_add(1, Ordering::Relaxed);
        let consts = self.consts.pin();
        if !consts.contains(&(unit, c)) {
            consts.insert((unit, c));
        }
    }

    /// Closed dependency head `cell` frozen by a worker (`bytes`, of meaning `out`), its record's
    /// key `key` over names key `names_at`: put into the table with no reads (a reader reads its
    /// crate's `WHOLE`), counted as a freeze of a dependency head, for the phase's put.
    pub(crate) fn put_closed(&self, cell: Want, bytes: &[u8], out: ContentId, key: Key, names_at: Key) -> Result<Put, OnceError> {
        let entry = Entry { want: cell, member: false, bytes, out, reads: &[], blooms: &[], semantic_deps: &[], heads: &[], consts: &[], record: Some((key, names_at)) };
        self.frozen.fetch_add(1, Ordering::Relaxed);
        self.deps_frozen.fetch_add(1, Ordering::Relaxed);
        self.put(entry)
    }

    pub(crate) fn with_globals(&mut self, globals: &Globals) {
        self.globals = Some(globals.clone());
        self.mount_epoch += 1;
    }

    /// From now on, closed dependency heads are found by key through `finder` (lane H9; the
    /// driver sets it before the Heads phase, engine_check.rs).
    pub(crate) fn find_dependencies(&mut self, finder: DependencyFinder<R>) {
        self.deps = Some(finder);
    }

    /// Cell `cell`'s standing to "valid by its key" ([`Keyed`]); `Unkeyed` with no finder.
    pub(crate) fn keyed(&self, cell: Want) -> Keyed {
        match &self.deps {
            Some(finder) => finder.keyed(cell),
            None => Keyed::Unkeyed,
        }
    }

    /// Read a committed outcome without reconstructing the cell's read lists.
    fn resident(&self, at: &[u8; WANT_BYTES]) -> Known<'_> {
        match self.cells.pin().get(at) {
            Some(CellOutcome::Frozen(entry)) => {
                if self.plant == OncePlant::ForgetAtPut && self.forgot.pin().contains(at) {
                    return Known::Freeze;
                }
                Known::Bytes(self.bytes_slab.get(entry.bytes))
            }
            Some(CellOutcome::Failed(failed)) => Known::Refused(NotTheirs::Failed { said: failed.cause.words }),
            None => Known::Freeze,
        }
    }

    /// The per-key initializer only reads immutable records. It never lowers a head or
    /// requests another cell, so two first readers share one validation without a wait graph.
    fn found_by_key(&self, cell: Want) -> Option<&[u8]> {
        let finder = self.deps.as_ref()?;
        let Keyed::Closed { key, names_at, .. } = finder.keyed(cell) else { return None };
        let mounted = || {
            let bytes = self.globals.as_ref()?.get(names_at, key)?;
            bytes.get(KEY_BYTES..).or_else(|| {
                self.read_fault.get_or_init(|| "mounted dependency head lacks its names key");
                None
            })
        };
        let pin = self.looked.pin();
        let slot = match pin.get(&key) {
            Some(slot) => slot,
            None if self.looked_count.load(Ordering::Relaxed) >= MOST_CELLS => {
                // Uncached probes must still surface malformed records. A borrowed hit
                // needs no slab slot here since no subsequent reader can reuse its handle.
                if let Some(bytes) = mounted() {
                    return Some(bytes);
                }
                let uncached = self.look_up(&finder.records, key, names_at, cell).and_then(|hit| match hit {
                    Some(Decoded::Borrowed(bytes)) => Ok(Some(bytes)),
                    Some(decoded) => self.retain_dependency(cell, decoded).map(|slice| Some(self.bytes_slab.get(slice))),
                    None => Ok(None),
                });
                return match uncached {
                    Ok(bytes) => bytes,
                    Err(why) => {
                        self.read_fault.get_or_init(|| why);
                        None
                    }
                };
            }
            None => match pin.try_insert(key, OnceLock::new()) {
                Ok(slot) => {
                    self.looked_count.fetch_add(1, Ordering::Relaxed);
                    slot
                }
                Err(occupied) => occupied.current,
            },
        };
        let mut first_mount = None;
        let looked = slot.get_or_init(|| {
            first_mount = mounted();
            let looked = if first_mount.is_some() {
                Looked::Mounted
            } else {
                match self.look_up(&finder.records, key, names_at, cell) {
                    Ok(Some(decoded)) => match self.retain_dependency(cell, decoded) {
                        Ok(slice) => Looked::FoundDecoded(slice),
                        Err(why) => Looked::Bad(why),
                    },
                    Ok(None) => Looked::Absent(self.mount_epoch),
                    Err(why) => Looked::Bad(why),
                }
            };
            if matches!(looked, Looked::Mounted | Looked::FoundDecoded(_)) {
                self.deps_found.fetch_add(1, Ordering::Relaxed);
            }
            looked
        });
        match *looked {
            Looked::FoundDecoded(slice) => Some(self.bytes_slab.get(slice)),
            Looked::Mounted => first_mount.or_else(mounted).or_else(|| {
                self.read_fault.get_or_init(|| "a validated dependency head vanished from its immutable mount");
                None
            }),
            // Only the snapshot miss is immutable. Bodies can mount a new generation
            // between dispatches, without changing the snapshot or clearing positive hits.
            Looked::Absent(epoch) if epoch == self.mount_epoch => None,
            Looked::Absent(_) => {
                let bytes = mounted();
                let refreshed = if bytes.is_some() { Looked::Mounted } else { Looked::Absent(self.mount_epoch) };
                pin.insert(key, OnceLock::from(refreshed));
                bytes
            }
            Looked::Bad(why) => {
                self.read_fault.get_or_init(|| why);
                None
            }
        }
    }

    fn look_up<'a>(
        &self, records: &'a R, key: Key, names_at: Key, cell: Want,
    ) -> Result<Option<Decoded<'a, SharedAlloc<'static>>>, &'static str> {
        let bytes = records.record(key)
            .map_err(|_| "the store's snapshot could not read a dependency head's record (engine_heads_once.rs `look_up`)")?;
        bytes.map(|raw| records.head_decoded(raw, names_at, cell, self.heap.shared())).transpose()
    }

    fn retain_dependency(&self, cell: Want, decoded: Decoded<'_, SharedAlloc<'static>>) -> Result<SliceRef, &'static str> {
        let shard = shard_of_want(cell);
        let len = decoded.as_slice().len();
        let slice = match decoded {
            Decoded::Borrowed(bytes) => self.bytes_slab.push(shard, bytes),
            Decoded::Owned(bytes) => self.bytes_slab.push_vec(shard, bytes),
        }.ok_or("the request's head byte slab is full (engine_heads_once.rs `look_up`)")?;
        self.bytes_held.fetch_add(u64::try_from(len).unwrap_or(u64::MAX), Ordering::Relaxed);
        Ok(slice)
    }

    /// Pending closed dependencies in key order. Keep conflicts so sealing can refuse them.
    pub(crate) fn pending_puts<'a, 's>(&'a self, alloc: Alloc<'s>) -> Scratch<'s, (Key, Key, &'a [u8])> {
        with alloc = alloc {
            let mut puts = Scratch::new();
            for &(key, names_at, bytes) in self.pending_closed.lock().iter() {
                puts.push((key, names_at, self.bytes_slab.get(bytes)));
            }
            puts.sort_unstable();
            puts.dedup();
            puts
        }
    }

    /// The model store staged `keys`. The planted bug stops answering their cells now.
    #[cfg(test)]
    pub(crate) fn mark_put(&mut self, keys: &[Key]) {
        self.pending_closed.lock().retain(|(key, _, _)| keys.binary_search(key).is_err());
        if self.plant == OncePlant::ForgetAtPut {
            let forgot = self.forgot.pin();
            for (at, outcome) in self.cells.pin().iter() {
                let CellOutcome::Frozen(entry) = outcome else { continue };
                if entry.record.is_some_and(|(key, _)| keys.binary_search(&key).is_ok()) && !forgot.contains(at) {
                    forgot.insert(*at);
                }
            }
        }
    }

    /// Advance the simulation's snapshot after its model commit.
    #[cfg(test)]
    pub(crate) fn committed(&mut self, records: R) {
        if let Some(finder) = &mut self.deps {
            finder.records = records;
        }
        self.looked.pin().clear();
        self.looked_count.store(0, Ordering::Relaxed);
    }
}

impl<R: HeadRecords> ShelfSource for HeadsOnce<R> {
    fn framed(&self, krate: CrateItemKey) -> Option<&[u8]> {
        let AuxVal::MemberImpl(stored) = self.aux.pin().get(&AuxKey::MemberImpl(krate)).copied()? else {
            return None;
        };
        let words = self.aligned_impl_slab.get(stored.framed);
        Some(bytes_of_slice(words))
    }
}

impl<R: HeadRecords> KnownHeads for HeadsOnce<R> {
    /// Prefer the request's own freezes, then mounted or standing dependency bytes.
    fn known(&self, cell: Want) -> Known<'_> {
        match self.resident(&want_bytes(cell)) {
            Known::Freeze => self.found_by_key(cell).map_or(Known::Freeze, Known::Bytes),
            hit => hit,
        }
    }

    // KnownHeads::known_or_claim maps a miss to Freeze(None). No head owns a claim.
    fn publish_closed(&self, want: Want, bytes: &[u8], out: ContentId) -> bool {
        let Keyed::Closed { key, names_at, .. } = self.keyed(want) else {
            return false;
        };
        self.put_closed(want, bytes, out, key, names_at).is_ok()
    }
}

/// The Heads stage's counts of the table (zero when no Heads phase ran).
pub(crate) fn counts(heads: &crate::engine_heads::HeadsStage) -> OnceCounts {
    heads.once_counts
}

/// The profile's line of the table (module docs, "THE MEASURE").
pub(crate) fn profile(counts: &OnceCounts, into: &mut blaze_own::String<&Frame>) {
    use core::fmt::Write as _;
    let _ = writeln!(
        into,
        "heads: cells {} · frozen {} (floor {}) · lowered {} · found in the table {} · frozen twice {} · constants: distinct {}, evaluated {} · reads a head task: mean {}, most {} (cells) · failures frozen alone {} · reads unequal at a race {}",
        counts.cells,
        counts.frozen,
        counts.cells,
        counts.lowered,
        counts.found,
        counts.twice,
        counts.consts,
        counts.evaluated,
        counts.read_mean(),
        counts.read_most,
        counts.alone,
        counts.reads_unequal
    );
    // THE BOUND of lane HF1 (rule 67): each distinct cell frozen or failed once a request; a
    // failed head is never frozen again alone with the job sources. The ratio is the work done
    // (freezes and failures published) over the floor (distinct cells frozen and failed).
    let done = u64::from(counts.frozen) + u64::from(counts.failed);
    let floor = u64::from(counts.cells) + u64::from(counts.failed_cells);
    let hundredths = (done * 100).checked_div(floor).unwrap_or(100);
    let _ = writeln!(
        into,
        "heads: failed: cells {} · failures published {} (floor {}) · failed twice at a race {} · frozen alone {} (floor 0 with the job sources) · frozen and failed {} over the floor {}: ratio {}.{:02}",
        counts.failed_cells,
        counts.failed,
        counts.failed_cells,
        counts.failed_twice,
        counts.alone,
        done,
        floor,
        hundredths / 100,
        hundredths % 100
    );
    // The freeze slabs live through the upstream waves.
    let _ = writeln!(
        into,
        "heads: table: entries {} (member {}, dependency {}), bytes held {} · dependency covers {} (unequal at a race {})",
        counts.cells, counts.members, counts.dependencies, counts.bytes_held, counts.covers, counts.covers_unequal
    );
    // A task's read of a closed dependency head is one cell.
    let _ = writeln!(
        into,
        "heads: dependency heads: found {}, frozen {} (floor: {} = 0 once a machine has run), sealed {} · member impl waits {} (timeouts {}) · dep_freeze {} ms · constants: hits {}, waits {}, const_eval {} ms · read list: mean {} cells, most {} (floor: a task's own cells + one a head read)",
        counts.deps_found,
        counts.deps_frozen,
        counts.deps_frozen,
        counts.deps_sealed,
        counts.flight_waits,
        counts.flight_timeouts,
        counts.dep_freeze_ns / 1_000_000,
        counts.const_hits,
        counts.const_waits,
        counts.const_eval_ns / 1_000_000,
        counts.read_mean(),
        counts.read_most
    );
}

/// A recursive head's own check scope. Crate positions in the index, the
/// source host and the impl tables must all describe this same reader.
pub(crate) struct ConstScope<'n> {
    pub(crate) opened: crate::run_names::Opened<'n>,
    pub(crate) lang: &'n [usize],
    pub(crate) tables: Option<&'n TableSet<'n>>,
}

type OpenConstScope<'r, 'n> = dyn Fn([u8; 8]) -> Result<(&'n ConstScope<'n>, &'n Index<'n>), &'static str> + 'r;

fn eval_unit(requester: [u8; 8], current: Option<(Want, bool)>) -> [u8; 8] {
    // Closed records omit the reads, but lookup must still use the owner's scope.
    match current {
        Some((owner, _)) if want_crate_prefix(owner) != blaze_scope::BUILTIN_PREFIX => want_crate_prefix(owner),
        // Builtins have no crate scope of their own.
        Some(_) | None => requester,
    }
}

/// A job source's constant evaluator: engine_head_consts.rs `HeadConsts` backed by concurrent
/// singleflight + value/read caching in [`HeadsOnce`], reusable per-worker `FreezeScratch`, and
/// optional paged [`ImplShelf`] tables (`TableSet::paged`) so `eval_len` avoids re-parsing unfiled
/// impl headers across `core`/`alloc`/`std`/deps.
pub(crate) struct OnceConsts<'r, 'n> {
    base: Tables<'r, 'n>,
    eval_sink: &'r dyn ReadSink,
    const_base: Option<(Tables<'r, 'n>, &'n TableSet<'n>)>,
    records: Option<&'n Records<'n>>,
    shelf: Option<&'r ImplShelf>,
    index: &'r Index<'n>,
    stretch: StretchBump<'n>,
    prepared: Option<PreparedStretch<'n>>,
    once: &'r HeadsOnce,
    unit: [u8; 8],
    owner_scope: Option<&'r OpenConstScope<'r, 'n>>,
    refusal: Option<&'r dyn Fn() -> Option<&'static str>>,
    scopes: Scratch<'static, ([u8; 8], &'n ConstScope<'n>, Option<&'n TableSet<'n>>, &'n Index<'n>)>,
    sources: Option<&'n dyn blaze_ladder::front2::body_host::BodySources>,
    texts: Option<&'n crate::job_texts::JobTexts<'n>>,
    owners: Option<&'r TrackedOwners<'r>>,
    clock: Option<&'r bstd::clock::Clock>,
    frame: &'n Frame,
    named: Option<(blaze_own::Box<Store<'n>, Alloc<'static>>, Keys)>,
    bucket_scratch: Option<FreezeScratch>,
    tables_checked: bool,
    tables_ready: bool,
}

impl<'r, 'n> OnceConsts<'r, 'n> {
    pub(crate) fn new(
        base: Tables<'r, 'n>,
        eval_sink: &'r dyn ReadSink,
        index: &'r Index<'n>,
        bump: blaze_own::Bump<'n>,
        frame: &'n Frame,
        once: &'r HeadsOnce,
        unit: [u8; 8],
    ) -> OnceConsts<'r, 'n> {
        OnceConsts {
            base,
            eval_sink,
            const_base: None,
            records: None,
            shelf: None,
            index,
            stretch: StretchBump::from_stretch(bump),
            prepared: None,
            once,
            unit,
            owner_scope: None,
            refusal: None,
            scopes: with alloc = once.heap.alloc() { Scratch::new() },
            sources: None,
            texts: None,
            owners: None,
            clock: None,
            frame,
            named: None,
            bucket_scratch: None,
            tables_checked: false,
            tables_ready: false,
        }
    }

    /// All misses share one preparation table. A job with only hits needs none.
    fn prepared(&mut self) -> PreparedStretch<'n> {
        *self.prepared.get_or_insert_with(|| PreparedStretch::new(self.stretch))
    }

    pub(crate) fn with_owner_scope(mut self, open: &'r OpenConstScope<'r, 'n>, refusal: &'r dyn Fn() -> Option<&'static str>) -> Self {
        self.owner_scope = Some(open);
        self.refusal = Some(refusal);
        self
    }

    pub(crate) fn with_sources(mut self, sources: Option<&'n dyn blaze_ladder::front2::body_host::BodySources>) -> OnceConsts<'r, 'n> {
        self.sources = sources;
        self
    }

    pub(crate) fn with_impl_tables(
        mut self,
        const_base: Option<(Tables<'r, 'n>, &'n TableSet<'n>)>,
        records: &'n Records<'n>,
        shelf: &'r ImplShelf,
    ) -> OnceConsts<'r, 'n> {
        self.const_base = const_base;
        self.records = Some(records);
        self.shelf = Some(shelf);
        self
    }

    pub(crate) fn with_context(
        mut self,
        texts: &'n crate::job_texts::JobTexts<'n>,
        owners: &'r TrackedOwners<'r>,
        clock: &'r bstd::clock::Clock,
    ) -> OnceConsts<'r, 'n> {
        self.texts = Some(texts);
        self.owners = Some(owners);
        self.clock = Some(clock);
        self
    }
}

impl<'n> ConstValues<'n> for OnceConsts<'_, 'n> {
    fn eval(&mut self, store: &mut Store<'n>, keys: &mut Keys, c: LibKey) -> Result<(), ConstFail> {
        // Only library items can be rebuilt from (unit, c). Anonymous, qualified
        // and inherent asks drain side tables and can file sibling results, so
        // they must always run in the requesting head's store.
        let named = matches!(keys.origin(checker_of(c)), Some(Origin::Item(key)) if *key == c)
            && store.maps.qpaths.borrow().is_empty()
            && store.maps.inherents.borrow().is_empty()
            && store.maps.anon_asked.borrow().is_empty();
        let current = self.owners.and_then(TrackedOwners::current);
        let unit = eval_unit(self.unit, current);
        let in_closed_dep = current.map_or(false, |(_, closed)| closed);
        let c_is_closed = self.once.is_closed_prefix(c.crate_prefix());

        let mut flight_guard = None;
        if named {
            let flight_key = if in_closed_dep && c_is_closed { ([0u8; 8], c) } else { (unit, c) };
            let mut waited = false;
            loop {
                if let Some((answer, reads)) = self.once.look_const(unit, c) {
                    // A cached Binding holds only a hashed name. Replaying it via read()
                    // would widen the owner's exact binding mask to all ones and cause
                    // equal freezes to disagree at shard commit. Re-evaluate only when
                    // this owner projects that binding onto its own ModNames cell.
                    if let Some((owner, false)) = current {
                        if self.owners.map_or(false, |owners| owners.interface_reads) && reads.iter().any(|read| matches!(read,
                                TableRead::Names(blaze_scope::names_cells::NameCell::Binding { module, .. })
                                    if module.crate_prefix() == owner.key().crate_prefix()
                            )) {
                            // The existing cache row remains usable by other owners.
                            break;
                        }
                    }
                    self.once.record_const_hit();
                    for &read in reads {
                        self.eval_sink.read(read);
                    }
                    answer.file(store, c);
                    return Ok(());
                }
                if in_closed_dep && c_is_closed {
                    if let Some(answer) = self.once.look_closed_const(c) {
                        self.once.record_const_hit();
                        answer.file(store, c);
                        return Ok(());
                    }
                }
                if waited {
                    break;
                }
                match self.once.acquire_const_flight(flight_key) {
                    Ok(guard) => {
                        flight_guard = guard;
                        break;
                    }
                    Err(()) => {
                        waited = true;
                        continue;
                    }
                }
            }
        }

        let began = self.clock.map(|clock| clock.now());
        self.once.evaluated_one(c, unit);

        if unit == self.unit && !self.tables_checked {
            self.tables_checked = true;
            if let (Some(_), Some(records), Some(shelf)) = (self.const_base, self.records, self.shelf) {
                self.tables_ready = self.once.ensure_member_tables(records, shelf, self.once.heap.alloc(), || {
                    self.refusal.and_then(|check| check())
                });
            }
        }
        let prepared = self.prepared();
        // An inherent lookup such as array.len() can probe every crate in
        // scope. Never let a downstream target participate in that lookup.
        let refuse = |why: &'static str| {
            if let Some(owners) = self.owners {
                owners.refuse(why);
            }
            ConstFail::Eval(why.into())
        };
        let check_owner = |opened: &crate::run_names::Opened<'n>| {
            match crate::engine_heads::source_refusal(opened, self.once.heap.alloc()) {
                Some(why) => Err(refuse(why)),
                None => Ok(()),
            }
        };
        let (eval_base, index, sources, foreign) = if unit != self.unit {
            let at = match self.scopes.binary_search_by_key(&unit, |row| row.0) {
                Ok(at) => at,
                Err(at) => {
                    let open = self.owner_scope.ok_or_else(|| refuse("recursive head requires its owner's scope"))?;
                    let (scope, index) = open(unit).map_err(refuse)?;
                    check_owner(&scope.opened)?;
                    let tables = if let Some(tables) = scope.tables {
                        let shelf = self.shelf.ok_or_else(|| refuse("recursive head requires its impl shelf"))?;
                        self.once.ensure_member_tables(scope.opened.records, shelf, self.once.heap.alloc(), || {
                            crate::engine_heads::source_refusal(&scope.opened, self.once.heap.alloc())
                                .or_else(|| self.refusal.and_then(|check| check()))
                        }).then_some(tables)
                    } else {
                        None
                    };
                    check_owner(&scope.opened)?;
                    with alloc = self.once.heap.alloc() { self.scopes.insert_shift(at, (unit, scope, tables, index)); }
                    at
                }
            };
            let &(_, scope, tables, index) = self.scopes.get(at)
                .ok_or_else(|| refuse("missing recursive head owner scope"))?;
            let base = Tables::new(blaze_ladder::front2::tables::view::TablesOpts {
                records: scope.opened.records, impls: tables, lang_crates: scope.lang, reads: self.eval_sink,
            });
            if let Some(tables) = tables {
                let _ = tables.take_notes();
            }
            let host: &'n dyn blaze_ladder::front2::body_host::BodySources = scope.opened.sources;
            (base, index, Some(host), Some(&scope.opened))
        } else {
            let base = if let (true, Some((base, tables))) = (self.tables_ready, self.const_base) {
                let _ = tables.take_notes();
                base
            } else {
                self.base
            };
            (base, self.index, self.sources, None)
        };

        let bucket_scratch = match self.bucket_scratch.as_mut() {
            Some(scratch) => scratch,
            None => {
                let scratch = FreezeScratch::new(512 << 20, 0, blaze_mem::Tag::Infer)
                    .map_err(|_| refuse("could not reserve constant-evaluation buckets scratch frame"))?;
                self.bucket_scratch.insert(scratch)
            }
        };

        let data_before = self.texts.map_or(0, |t| t.data.borrow().len());
        let (res, recorded) = if named {
            // A miss must neither see the caller's accumulated definitions nor
            // leak the evaluator's transitive keys, heads or constants into the
            // head being frozen. Only the same answer as a hit crosses back.
            let (eval_store, eval_keys) = match self.named.as_mut() {
                Some((inner, inner_keys)) => {
                    inner.reset(store.sized, store.pointers);
                    inner_keys.clear();
                    (inner, inner_keys)
                }
                None => {
                    let alloc = store.tys.alloc();
                    let inner = blaze_ladder::front2::tables::head::store_boxed(store.sized, store.pointers, self.frame, alloc);
                    let (inner, inner_keys) = self.named.insert((inner, Keys::new_in(alloc)));
                    (inner, inner_keys)
                }
            };
            eval_keys.item(c).map_err(|error| ConstFail::Body {
                item: checker_of(c),
                error: blaze_ladder::front2::body::BodyError::Head {
                    item: c, error: blaze_ladder::front2::heads::HeadError::key(error),
                },
            })?;
            let local = Recorder::new(RecorderOpts { alloc: self.once.heap.alloc() });
            let res = {
                let tee = TeeSink { primary: self.eval_sink, local: &local };
                HeadConsts::over_prepared(eval_base.reading_into(&tee), index, prepared)
                    .with_sources(sources)
                    .eval_with_scratch(eval_store, eval_keys, c, bucket_scratch)
            };
            let res = res.and_then(|()| ConstAnswer::from_eval(eval_store, c));
            let recorded = match res {
                Ok(answer) => {
                    answer.file(store, c);
                    // The primary owner recorder receives every read and reports
                    // overflow. Never cache a truncated secondary recording.
                    local.finish().ok().map(|reads| (answer, reads))
                }
                Err(_) => None,
            };
            (res.map(|_| ()), recorded)
        } else {
            let res = HeadConsts::over_prepared(eval_base.reading_into(self.eval_sink), index, prepared)
                .with_sources(sources)
                .eval_with_scratch(store, keys, c, bucket_scratch);
            (res, None)
        };

        if let (Some(clock), Some(began)) = (self.clock, began) {
            let elapsed = clock.now().since(began).map_or(0, crate::engine_times::ns);
            self.once.add_const_eval_ns(elapsed);
        }

        if let Some(opened) = foreign {
            let texts = self.texts.ok_or_else(|| refuse("outer head lacks a source host"))?;
            texts.data.borrow_mut().append(&mut opened.sources.0.data.borrow_mut());
            check_owner(opened)?;
        }
        if let Some(why) = self.refusal.and_then(|check| check()) {
            return Err(refuse(why));
        }
        let data_after = self.texts.map_or(0, |t| t.data.borrow().len());
        if data_after > data_before {
            if let Some(owners) = self.owners {
                let (owner, _) = current.ok_or_else(|| refuse("constant evaluated outside a head"))?;
                let mut data = owners.data_owners.borrow_mut();
                let owner_alloc = data.get().1;
                with alloc = owner_alloc { data.extend_from_iter((data_before..data_after).map(|at| (at, Some(owner)))); }
            }
        }
        if res.is_ok() && data_after == data_before {
            if let Some((answer, reads)) = recorded {
                self.once.put_const(unit, c, answer, &reads, c_is_closed);
            }
        }
        drop(flight_guard);
        res
    }
}

/// Precomputed per-crate scope placement entry for one crate in a split job's scope, sorted by
/// `prefix`: allows [`place_read`] to resolve `TableRead::Names` without re-hashing
/// `crate_scope_name`, querying `view.cell(CELLS)`, or hashing `NameCell::key()` for dependencies.
#[derive(Clone, Copy)]
pub(crate) struct ScopeCrate {
    pub(crate) prefix: [u8; 8],
    pub(crate) scope: Name,
    pub(crate) is_member: bool,
    pub(crate) has_cells: bool,
}

/// What one job's heads are frozen with (engine_heads.rs `heads_of`, once a job).
pub(crate) struct JobCx<'j, 't, 'n, 'v, 'w> {
    /// The first source or recorder refusal, including recursive owners.
    pub(crate) refusal: &'j dyn Fn() -> Option<&'static str>,
    /// The job's view, recording nowhere (its reads are taken by the recorders below).
    pub(crate) base: Tables<'j, 'n>,
    /// The job's view recording into `names`: the shared source's names.
    pub(crate) shared: Tables<'t, 'n>,
    pub(crate) view: View<'v, 'w>,
    pub(crate) records: &'n Records<'n>,
    pub(crate) subjects: &'j Subjects,
    pub(crate) crates: &'j [crate::run_names::Crate<'j>],
    pub(crate) index: &'j Index<'n>,
    pub(crate) sized: Option<LibKey>,
    /// The program's receiver pointer types, found once a job (engine_heads.rs `heads_of`; front2
    /// receiver.rs `Pointers::find`): every freeze's store is made with them.
    pub(crate) pointers: Pointers,
    /// What finding `pointers` read, as cells (the lang index's rows and alloc's `rc::Rc` and
    /// `sync::Arc` paths), sorted: EVERY cell's read (rule 21), as any head's verdict on a
    /// receiver may rest on them. A dependency's are its `WHOLE` ([`coarse`]): a few cells.
    pub(crate) pointer_reads: &'j dyn Fn(Want) -> Result<&'j [CellId], &'static str>,
    pub(crate) frame: &'n Frame,
    pub(crate) g: Alloc<'static>,
    pub(crate) once: JobTable<'j>,
    pub(crate) tracked: &'j TrackedOwners<'j>,
    /// The freeze's names reads, by owner.
    pub(crate) names: &'j OwnedRecorder<'static>,
    /// The constants' evaluation's names reads, by owner.
    pub(crate) evals: &'j OwnedRecorder<'static>,
    /// The scope names of the job's crates that are members (sorted): every other crate's names
    /// reads are kept at its record's `WHOLE` ([`coarse`]).
    pub(crate) members: &'j [Name],
    /// Precomputed scope metadata for each crate in `records`, sorted by 8-byte crate prefix.
    pub(crate) crate_scopes: &'j [ScopeCrate],
    /// Body expansion sources (`include_str!`, `include_bytes!`, `env!`) for head constant evaluation.
    pub(crate) sources: Option<&'n dyn blaze_ladder::front2::body_host::BodySources>,
    /// Underlying `JobTexts` recording data-file reads made during head constant evaluation (rule 21).
    pub(crate) texts: &'n crate::job_texts::JobTexts<'n>,
}

/// Whether `want`'s item is a member crate's: its key's crate prefix is a member unit's (one of
/// `subjects`', sorted by prefix first), as engine_heads.rs `Owners::place` judges it.
pub(crate) fn is_member(subjects: &Subjects, want: Want) -> bool {
    let prefix = want.key().crate_prefix();
    let from = subjects.partition_point(|row| row.prefix < prefix);
    subjects.get(from).map_or(false, |row| row.prefix == prefix)
}

/// Scratch batches can be reset within a large shard. Keep their results in stable
/// phase storage, in freeze order. Only the index and single appender are worker-local.
pub(crate) struct ShardOutcomes<'p> {
    rows: blaze_own::SharedSegs<ShardRow<'p>, SharedAlloc<'p>>,
    covers: blaze_own::SharedSegs<ShardCover<'p>, SharedAlloc<'p>>,
    alloc: SharedAlloc<'p>,
}

struct ShardCover<'p> {
    want: Want,
    cells: SVec<'p, CellId>,
    members: SVec<'p, Want>,
}

impl ShardCover<'_> {
    fn view(&self) -> Cover<'_> {
        Cover { cells: &self.cells, members: &self.members }
    }
}

struct ShardRow<'p> {
    want: Want,
    reads: SVec<'p, CellId>,
    heads: SVec<'p, Want>,
    result: ShardResult<'p>,
}

enum ShardResult<'p> {
    Frozen {
        member: bool,
        bytes: SVec<'p, u8>,
        out: ContentId,
        blooms: SVec<'p, (CellId, blaze_engine::ModBloom)>,
        semantic_deps: SVec<'p, [u8; 8]>,
        consts: SVec<'p, (LibKey, u128)>,
        record: Option<(Key, Key)>,
    },
    Failed(Cause, Option<Want>),
}

impl ShardRow<'_> {
    fn view(&self) -> Result<Entry<'_>, FailedEntry<'_>> {
        let Self { want, reads, heads, result } = self;
        match result {
            ShardResult::Frozen { member, bytes, out, blooms, semantic_deps, consts, record } => Ok(Entry {
                want: *want, member: *member, bytes, out: *out, reads, blooms, semantic_deps, heads, consts, record: *record,
            }),
            ShardResult::Failed(cause, needs) => Err(FailedEntry { want: *want, cause: *cause, needs: *needs, reads, heads }),
        }
    }
}

impl<'p> ShardOutcomes<'p> {
    pub(crate) fn new(alloc: SharedAlloc<'p>) -> Self {
        Self { rows: blaze_own::SharedSegs::new_in(alloc), covers: blaze_own::SharedSegs::new_in(alloc), alloc }
    }

    pub(crate) fn memo(&self) -> Result<ShardMemo<'_, 'p>, &'static str> {
        Ok(ShardMemo {
            output: self,
            writer: RefCell::new(self.rows.appender().ok_or("head shard already has a writer")?),
            index: RefCell::new(blaze_hash::HashMap::new_in(self.alloc)),
            cover_writer: RefCell::new(self.covers.appender().ok_or("head shard already has a cover writer")?),
            cover_index: RefCell::new(blaze_hash::HashMap::new_in(self.alloc)),
        })
    }

    fn copy<T: Copy>(&self, items: &[T]) -> SVec<'p, T> {
        let mut owned = Vec::with_capacity_in(items.len(), self.alloc);
        owned.extend_from_slice(items);
        owned
    }

    pub(crate) fn commit<R: HeadRecords>(&self, once: &HeadsOnce<R>) -> Result<(), OnceError> {
        for at in 0..self.rows.len() {
            match self.rows.get(at).ok_or(OnceError::MissingShardRow { table: "rows", at })?.view() {
                Ok(entry) => {
                    once.put(entry)?;
                    once.frozen.fetch_add(1, Ordering::Relaxed);
                    if entry.record.is_some() {
                        once.deps_frozen.fetch_add(1, Ordering::Relaxed);
                    }
                }
                Err(entry) => { once.put_failed(entry)?; }
            }
        }
        for at in 0..self.covers.len() {
            let cover = self.covers.get(at).ok_or(OnceError::MissingShardRow { table: "covers", at })?;
            // Covers ending at member cells depend on the asking unit's placement.
            if cover.members.is_empty() {
                match once.cover_of(cover.want) {
                    Some(held) if held != cover.view() => return Err(OnceError::Unequal { cell: cover.want, difference: Difference::Cover }),
                    Some(_) => {}
                    None => { once.put_cover(cover.want, cover.view())?; }
                }
            }
        }
        Ok(())
    }
}

pub(crate) struct ShardMemo<'m, 'p> {
    output: &'m ShardOutcomes<'p>,
    writer: RefCell<blaze_own::Appender<'m, ShardRow<'p>, SharedAlloc<'p>>>,
    index: RefCell<blaze_hash::HashMap<[u8; WANT_BYTES], &'m ShardRow<'p>, SharedAlloc<'p>>>,
    cover_writer: RefCell<blaze_own::Appender<'m, ShardCover<'p>, SharedAlloc<'p>>>,
    cover_index: RefCell<blaze_hash::HashMap<[u8; WANT_BYTES], &'m ShardCover<'p>, SharedAlloc<'p>>>,
}

impl ShardMemo<'_, '_> {
    pub(crate) fn table<'j>(&'j self, shared: &'j HeadsOnce) -> JobTable<'j> {
        JobTable { local: self, shared }
    }
}

/// Erase the appender lifetime at the job boundary. Returned views borrow the
/// append-only rows, never the mutable index or a scratch allocation.
pub(crate) trait LocalHeads {
    fn cover_of(&self, cell: Want) -> Option<Cover<'_>>;
    fn remember_cover(&self, cell: Want, made: Cover<'_>) -> Result<Cover<'_>, OnceError>;
    fn get(&self, cell: Want) -> Option<Result<Entry<'_>, FailedEntry<'_>>>;
    fn insert(&self, row: Result<Entry<'_>, FailedEntry<'_>>) -> Result<(), OnceError>;

    #[cfg(test)]
    fn put(&self, entry: Entry<'_>) -> Result<(), OnceError> {
        self.insert(Ok(entry))
    }

    fn known<'a>(&'a self, shared: &'a HeadsOnce, cell: Want) -> Known<'a> {
        match self.get(cell) {
            Some(Ok(entry)) => Known::Bytes(entry.bytes),
            Some(Err(entry)) => Known::Refused(NotTheirs::Failed { said: entry.cause.words }),
            None => shared.known(cell),
        }
    }
}

impl LocalHeads for ShardMemo<'_, '_> {
    fn cover_of(&self, cell: Want) -> Option<Cover<'_>> {
        self.cover_index.borrow().get(&want_bytes(cell)).copied().map(ShardCover::view)
    }

    fn remember_cover(&self, cell: Want, made: Cover<'_>) -> Result<Cover<'_>, OnceError> {
        if self.output.covers.len() >= MOST_CELLS {
            return Err(OnceError::Full { cell, most: MOST_CELLS });
        }
        let output = self.output;
        let at = self.cover_writer.borrow_mut().try_push(ShardCover {
            want: cell, cells: self.output.copy(made.cells), members: self.output.copy(made.members),
        }).map_err(|err| OnceError::ShardAllocation(err.why))?;
        let cover = output.covers.get(at).ok_or(OnceError::MissingShardRow { table: "covers", at })?;
        self.cover_index.borrow_mut().insert(want_bytes(cell), cover);
        Ok(cover.view())
    }

    fn get(&self, cell: Want) -> Option<Result<Entry<'_>, FailedEntry<'_>>> {
        self.index.borrow().get(&want_bytes(cell)).copied().map(ShardRow::view)
    }

    fn insert(&self, row: Result<Entry<'_>, FailedEntry<'_>>) -> Result<(), OnceError> {
        let (cell, reads, heads) = match row {
            Ok(e) => (e.want, e.reads, e.heads),
            Err(e) => (e.want, e.reads, e.heads),
        };
        if let Some(held) = self.get(cell) {
            return match (held, row) {
                (a, b) if a == b => Ok(()),
                (Ok(a), Ok(b)) => Err(OnceError::Unequal { cell, difference: Difference::between(a, b) }),
                (Err(_), Err(_)) => Err(OnceError::UnequalFailure { cell }),
                (Ok(_), Err(e)) => Err(OnceError::FrozenAndFailed {
                    cell, direction: Conflict::MemoFailed, cause: e.cause, needs: e.needs,
                }),
                (Err(e), Ok(_)) => Err(OnceError::FrozenAndFailed {
                    cell, direction: Conflict::MemoFrozen, cause: e.cause, needs: e.needs,
                }),
            };
        }
        if self.output.rows.len() >= MOST_CELLS {
            return Err(OnceError::Full { cell, most: MOST_CELLS });
        }
        let output = self.output;
        let result = match row {
            Ok(e) => ShardResult::Frozen {
                member: e.member, bytes: output.copy(e.bytes), out: e.out,
                blooms: output.copy(e.blooms), semantic_deps: output.copy(e.semantic_deps),
                consts: output.copy(e.consts), record: e.record,
            },
            Err(e) => ShardResult::Failed(e.cause, e.needs),
        };
        let at = self.writer.borrow_mut().try_push(ShardRow {
            want: cell, reads: output.copy(reads), heads: output.copy(heads), result,
        }).map_err(|err| OnceError::ShardAllocation(err.why))?;
        let row = output.rows.get(at).ok_or(OnceError::MissingShardRow { table: "rows", at })?;
        self.index.borrow_mut().insert(want_bytes(cell), row);
        Ok(())
    }
}

pub(crate) struct JobTable<'j> {
    local: &'j dyn LocalHeads,
    shared: &'j HeadsOnce,
}

impl<'j> JobTable<'j> {
    fn cover_of(&self, cell: Want) -> Option<Cover<'j>> {
        self.local.cover_of(cell).or_else(|| self.shared.cover_of(cell))
    }

    fn look(&self, cell: Want) -> Option<Entry<'_>> {
        match self.local.get(cell) {
            Some(row) => row.ok(),
            None => self.shared.look(cell),
        }
    }

    pub(crate) fn look_failed(&self, cell: Want) -> Option<FailedEntry<'_>> {
        match self.local.get(cell) {
            Some(row) => row.err(),
            None => self.shared.look_failed(cell),
        }
    }

    fn read_of(&self, cell: Want) -> Option<(&[CellId], &[Want])> {
        match self.local.get(cell) {
            Some(Ok(e)) => Some((e.reads, e.heads)),
            Some(Err(e)) => Some((e.reads, e.heads)),
            None => self.shared.read_of(cell),
        }
    }
}

/// SeededHeads owns the active recursion. Publish complete metadata only at
/// the end of an ask, once all data-file reads are available.
impl KnownHeads for JobTable<'_> {
    fn known(&self, cell: Want) -> Known<'_> {
        self.local.known(self.shared, cell)
    }
}

/// Head `want` of task `name`, frozen through the job's one source (module docs): its result,
/// every cell the source froze for it published, and the task's reads given to `push`; a reason
/// the task fails for in `failed`.
pub(crate) fn one_head<'n, 's: 'n>(
    job: &JobCx<'_, '_, 'n, '_, '_>,
    source: &mut SeededHeads<'n, '_, Tables<'_, 'n>>,
    owners: &RefCell<Owners<'s>>,
    want: Want,
    task: &Task,
    push: &mut dyn FnMut(CellId),
    failed: &mut Option<&'static str>,
) -> Result<HeadDone<'static>, Cause> {
    let name = task.planned.name;
    // One entry can publish several heads. A fact read from one of its own
    // heads contributes to this task's result without a dependency on itself.
    let push = &mut |id: CellId| {
        if id.of != name {
            push(id);
        }
    };
    match job.once.shared.sources {
        Sources::Job => {}
        #[cfg(test)]
        Sources::Head => {
            let mut owners_guard = owners.borrow_mut();
            return alone(job, &mut owners_guard, want, task, push, failed);
        }
    }
    let mark = source.kept_len();
    let fail_mark = source.failed_len();
    let data_mark = job.texts.data.borrow().len();
    job.tracked.data_owners.borrow_mut().clear();
    // The task's own lookups (its item's text, `cell_of`) are its cell's.
    job.names.enter(want);
    job.evals.enter(want);
    let made = head_task_with_key(job.shared, source, want, task.key, job.g);
    job.names.leave();
    job.evals.leave();
    // A refused read may look like NoText at a leaf and Needs at every
    // ancestor. None of those rows describes a completed evaluation.
    if let Some(why) = (job.refusal)().or(*failed) {
        failed.get_or_insert(why);
        return Err(Cause::new(crate::engine_head_notes::RootKind::Engine, why));
    }
    let mut owners_guard = owners.borrow_mut();
    let data_cells = match data_read_cells(job, data_mark) {
        Some(cells) => cells,
        None => {
            failed.get_or_insert(UNPLANNED_DATA_CELL);
            return Err(Cause::new(crate::engine_head_notes::RootKind::Engine, UNPLANNED_DATA_CELL));
        }
    };
    for &id in data_cells.iter() {
        push(id);
    }
    // Keep the task's full data reads above. Each recursive outcome owns only
    // the files read while evaluating that cell, independent of sibling order.
    let data_owners = job.tracked.data_owners.borrow();
    let mut owned_data = with alloc = job.g { Scratch::with_capacity(data_cells.len()) };
    for (offset, id) in data_cells.into_iter().enumerate() {
        let owner = data_owners.binary_search_by_key(&(data_mark + offset), |&(at, _)| at)
            .map_or(Some(want), |at| data_owners.as_slice().get(at).and_then(|row| row.1));
        if let Some(owner) = owner {
            with alloc = job.g { owned_data.push((owner, id)); }
        }
    }
    owned_data.sort_unstable_by_key(|&(owner, _)| want_bytes(owner));
    if let Err(why) = publish_since(job, &mut owners_guard, source, mark, fail_mark, &owned_data) {
        failed.get_or_insert(why);
        return Err(Cause::new(crate::engine_head_notes::RootKind::Engine, why));
    }
    let result = head_result(job, source, want, made);
    if result.is_err() {
        // A head that did not freeze (lane HF1): its failure the table's entry, put by this job
        // or another, never frozen again (module docs).
        match job.once.look_failed(want) {
            Some(entry) => {
                if let Err(why) = reads_from(job, &mut owners_guard, want, name, entry.reads, entry.heads, push) {
                    failed.get_or_insert(why);
                }
            }
            // A failure no cell keeps (no text, a chain too deep, too many attempts; a need
            // refused for an engine's lack): the task's own, with its own lookups.
            None => {
                let placed = cell_reads(job, &mut owners_guard, want, &[]).and_then(|reads| reads_from(job, &mut owners_guard, want, name, &reads, &[], push));
                if let Err(why) = placed {
                    failed.get_or_insert(why);
                }
            }
        }
        return result;
    }
    if let Err(why) = task_reads(job, &mut owners_guard, want, name, push) {
        failed.get_or_insert(why);
    }
    result
}

const UNPLANNED_DATA_CELL: &str = "a data file read while evaluating a head's constant has no planned cell in this request (rule 21)";

/// Data-file cells read via `include_str!`/`include_bytes!` while evaluating a head's constant
/// since `from` in `job.texts.data` (rule 21: every read file enters the cell's read list).
fn data_read_cells<'n>(job: &JobCx<'_, '_, 'n, '_, '_>, from: usize) -> Option<Scratch<'static, CellId>> {
    let data = job.texts.data.borrow();
    let slice = data.get(from..).unwrap_or(&[]);
    let mut out: Scratch<'static, CellId> = with alloc = job.g { Scratch::with_capacity(slice.len()) };
    for &(path, _, bytes) in slice {
        let file = CellId { of: Name::file(path.as_bytes()), cell: WHOLE };
        let seen = bytes.map_or_else(crate::data_include::absent_out, crate::data_include::data_out);
        if job.view.cell(&file) == seen {
            with alloc = job.g { out.push(file); }
            continue;
        }
        let data_cell = CellId { of: file.of, cell: crate::engine_tasks::DATA };
        if job.view.cell(&data_cell) == seen {
            with alloc = job.g { out.push(data_cell); }
            continue;
        }
        return None;
    }
    // Preserve data indices until publication. Task and cell reads are sorted at their boundaries.
    Some(out)
}

/// Preparing an outcome can read additional source (for example, the path
/// printed in a cause). Check again at the actual memo write.
pub(crate) fn publish_head(
    local: &dyn LocalHeads,
    refusal: &dyn Fn() -> Option<&'static str>,
    row: Result<Entry<'_>, FailedEntry<'_>>,
    g: Alloc<'static>,
) -> Result<(), &'static str> {
    if let Some(why) = refusal() {
        return Err(why);
    }
    local.insert(row).map_err(|error| leak(g, format_args!("{error}")))
}

/// Every cell `source` froze itself from its kept index `mark` on, and every cell that failed in
/// it from its failure mark `fail_mark` on (lane HF1), put into the table with its own reads
/// (taken by owner from the job's recorders).
fn publish_since<'n, 's: 'n>(job: &JobCx<'_, '_, 'n, '_, '_>, owners: &mut Owners<'s>, source: &mut SeededHeads<'n, '_, Tables<'_, 'n>>, mark: usize, fail_mark: usize, data_cells: &[(Want, CellId)]) -> Result<(), &'static str> {
    let g = job.g;
    // one_head groups each owner's data reads once, before traversing the
    // recursive results. A sibling's includes never enter this cell's key.
    let add_data = |want: Want, reads: &mut Scratch<'static, CellId>| {
        if data_cells.is_empty() {
            return;
        }
        let key = want_bytes(want);
        let start = data_cells.partition_point(|&(owner, _)| want_bytes(owner) < key);
        let before = reads.len();
        with alloc = g { reads.extend_from_iter(data_cells.iter().skip(start).take_while(|row| row.0 == want).map(|row| row.1)); }
        if reads.len() != before {
            reads.sort_unstable();
            reads.dedup();
        }
    };
    let mut gave_up: Scratch<'static, (Want, Cause, Option<Want>, Scratch<'static, Want>)> = with alloc = g { Scratch::new() };
    for (w, failure, heads) in source.failures_from(fail_mark) {
        let Some((cause, needs)) = published(w, failure, job.records, g) else { continue };
        let mut owned_heads = with alloc = g { Scratch::with_capacity(heads.len()) };
        with alloc = g { owned_heads.extend_from_slice(heads); }
        with alloc = g { gave_up.push((w, cause, needs, owned_heads)); }
    }
    for (want, cause, needs, heads) in gave_up.iter() {
        let mut reads = cell_reads(job, owners, *want, &[])?;
        add_data(*want, &mut reads);
        let entry = FailedEntry { want: *want, cause: *cause, needs: *needs, reads: &reads, heads };
        publish_head(job.once.local, job.refusal, Err(entry), g)?;
    }
    let mut fresh: Scratch<'static, Want> = with alloc = g { Scratch::new() };
    with alloc = g { fresh.extend_from_iter(source.frozen_from(mark).map(|(w, _)| w)); }
    for w in fresh.iter().copied() {
        let (frozen, read) = source.cell(w).map_err(|_| "a cell its job's source froze could not be read back (front2 tables/head.rs `HeadCells::cell`)")?;
        // A CLOSED dependency's head (lane H9): valid by its key, read as its crate's `WHOLE`
        // cell, so its reads, heads and constants are kept nowhere; its record's key is.
        if let Keyed::Closed { key, names_at, .. } = job.once.shared.keyed(w) {
            publish_head(job.once.local, job.refusal, Ok(Entry {
                want: w, bytes: frozen.bytes(), out: frozen.meaning(), member: false,
                reads: &[], heads: &[], consts: &[], blooms: &[], semantic_deps: &[],
                record: Some((key, names_at)),
            }), g)?;
            continue;
        }
        let mut reads = cell_reads(job, owners, w, read.consts)?;
        add_data(w, &mut reads);
        let blooms = cell_blooms(job, w);
        let semantic_deps = cell_semantic_deps(job, w, read.heads, read.consts);
        let entry = Entry {
            want: w,
            member: is_member(job.subjects, w),
            bytes: frozen.bytes(),
            out: frozen.meaning(),
            reads: &reads,
            blooms: &blooms,
            semantic_deps: &semantic_deps,
            heads: read.heads,
            consts: read.consts,
            record: None,
        };
        publish_head(job.once.local, job.refusal, Ok(entry), g)?;
    }
    Ok(())
}

/// Cell `w`'s own reads as cells, sorted, each once (module docs): its names reads by owner, its
/// evaluation's, and the text cell of each constant `consts` holds.
fn cell_reads<'n, 's: 'n>(job: &JobCx<'_, '_, 'n, '_, '_>, owners: &mut Owners<'s>, w: Want, consts: &[(LibKey, u128)]) -> Result<Scratch<'static, CellId>, &'static str> {
    let g = job.g;
    // Recursive and direct freezes of this cell use the same receiver
    // pointers. Preserve their lookup dependencies on hits and failures too.
    let pointers = (job.pointer_reads)(w)?;
    let mut out: Scratch<'static, CellId> = with alloc = g { Scratch::with_capacity(16 + consts.len() + pointers.len()) };
    with alloc = g { out.extend_from_slice(pointers); }
    names_of(job, owners, job.names, w, &mut |id| with alloc = g { out.push(id) })?;
    names_of(job, owners, job.evals, w, &mut |id| with alloc = g { out.push(id) })?;
    for (c, _) in consts.iter() {
        match text_cell(job.records, job.subjects, *c) {
            Ok(Some(id)) => with alloc = g { out.push(id) },
            // A builtin type: no text, no cell (engine_head_consts.rs `text_cell`).
            Ok(None) => {}
            Err(unplaced) => {
                let shown = UnplacedIn { unplaced: &unplaced, crates: job.crates };
                return Err(leak(g, format_args!("a constant its head holds is of no crate of its scope: {shown}")));
            }
        }
    }
    out.sort_unstable();
    out.dedup();
    Ok(out)
}

/// `w`'s reads in `recorder`, each as the cell a reader records (engine_heads.rs `names_read`).
fn names_of<'n, 's: 'n>(job: &JobCx<'_, '_, 'n, '_, '_>, owners: &mut Owners<'s>, recorder: &OwnedRecorder<'_>, w: Want, out: &mut dyn FnMut(CellId)) -> Result<(), &'static str> {
    let mut result = Ok(());
    recorder
        .reads_of(w, &mut |one| {
            if result.is_ok() {
                result = place_read(job, owners, w, one).map(|cell| {
                    if let Some(id) = cell {
                        out(id);
                    }
                });
            }
        })
        .map_err(|e| leak(job.g, format_args!("its head's freeze: {e}")))?;
    result
}

/// Projects a [`blaze_scope::names_cells::NameCell`] read by a `Signature` head task under
/// `ScopeReadsAs::Interface`:
///
/// - **Foreign crates (`cell.crate_prefix() != own_prefix`)**: returns `None`, keeping the exact
///   per-symbol `NameCell::Binding { module, name }`, structural `NameCell::Module { module }`
///   (logged lazily by `LoggedScope` ONLY for actual globs, misses, traits, refused calls, or
///   absent modules), and exact crate metadata (`NameCell::Root`, `Lang`, `Incoherent`, `Files`,
///   etc.). This eliminates both 128-bit `ModBloom` false positives on `ModExports` and
///   `files_digest` invalidation cascades through `InterfaceCell::CrateMeta` when a root crate
///   like `bstd` moves `pub mod pointer;` -> `pub use blaze_data::pointer;`.
/// - **Own crate (`cell.crate_prefix() == own_prefix`)**:
///   - `Binding { module, .. } | Module { module } | Textual { module }` -> `InterfaceCell::ModNames { module }`
///     (paired with exact per-module 128-bit `ModBloom` masks in [`cell_blooms`]).
///   - Crate-metadata cells (`Root`, `Files`, `Lang`, ...) stay exact (`None`) so adding/removing
///     a submodule file (`NameCell::Files`) never wakes `NameCell::Root` readers via `CrateMeta`.
pub(crate) fn project_head_interface_cell(
    own_prefix: [u8; 8],
    cell: blaze_scope::names_cells::NameCell,
) -> Option<blaze_drive::cells::Cell> {
    use blaze_scope::names_cells::{InterfaceCell, NameCell};
    match cell {
        NameCell::Binding { module, .. }
        | NameCell::Module { module }
        | NameCell::Textual { module }
            if module.crate_prefix() == own_prefix =>
        {
            Some(blaze_drive::cells::Cell(InterfaceCell::ModNames { module }.key()))
        }
        NameCell::Binding { .. } | NameCell::Module { .. } | NameCell::Textual { .. }
        | NameCell::Root { .. } | NameCell::Lang { .. } | NameCell::Incoherent { .. }
        | NameCell::InternalSymbols { .. } | NameCell::Links { .. } | NameCell::Files { .. }
        | NameCell::Extensions { .. } | NameCell::CfgAtoms { .. } | NameCell::Exports { .. }
        | NameCell::Variants { .. } | NameCell::Item { .. } | NameCell::Members { .. }
        | NameCell::Expansion { .. } | NameCell::MemberOf { .. } | NameCell::VariantOf { .. }
        | NameCell::Beginning { .. } | NameCell::ImplRows { .. } | NameCell::Whole { .. } => None,
    }
}

/// A recorded head fact names the item by checker key. The Signature task
/// publishes the cell from the member listing, just as it does for a frozen need.
fn place_read<'n, 's: 'n>(job: &JobCx<'_, '_, 'n, '_, '_>, owners: &mut Owners<'s>, owner: Want, read: TableRead) -> Result<Option<CellId>, &'static str> {
    let interface_own = job.tracked.interface_reads.then(|| want_crate_prefix(owner));
    if read.is_source() {
        return source_read(job.records, job.subjects, read).map_err(|unplaced| {
            let shown = UnplacedIn { unplaced: &unplaced, crates: job.crates };
            leak(job.g, format_args!("placing a head's source read: {shown}"))
        });
    }
    // Fast path for `TableRead::Names`: resolve crate scope from precomputed `job.crate_scopes`,
    // skipping `crate_scope_name` BLAKE3, `view.cell(CELLS)`, and (for dependencies) `NameCell::key()`.
    if let TableRead::Names(name_cell) = read {
        let krate = name_cell.crate_prefix();
        if krate == blaze_scope::BUILTIN_PREFIX {
            return Ok(None);
        }
        if let Ok(at) = job.crate_scopes.binary_search_by_key(&krate, |c| c.prefix) {
            if let Some(&sc) = job.crate_scopes.get(at) {
                if !sc.is_member || !sc.has_cells {
                    return Ok(Some(CellId { of: sc.scope, cell: WHOLE }));
                }
                let cell = interface_own
                    .and_then(|own| project_head_interface_cell(own, name_cell))
                    .unwrap_or_else(|| blaze_drive::cells::Cell(read.cell()));
                return Ok(Some(CellId { of: sc.scope, cell }));
            }
        }
    }
    let Some(mut id) = cell_id(job.base, read).map_err(|why| leak(job.g, format_args!("placing a head's read {read:?}: {why}")))? else {
        return Ok(None);
    };
    if let (Some(own_prefix), TableRead::Names(name_cell)) = (interface_own, read) {
        if let Some(projected) = project_head_interface_cell(own_prefix, name_cell) {
            id.cell = projected;
        }
    }
    let cell = match read {
        TableRead::Head { .. } => match owners.place(job.records, &id, job.g) {
            Some(HeadAt::Cell { cell, .. }) => cell,
            Some(HeadAt::Dependency(scope) | HeadAt::OfTheBody(scope)) => CellId { of: scope, cell: WHOLE },
            Some(HeadAt::Unlisted { why, .. }) => return Err(leak(job.g, format_args!("placing head fact {id:?}: {why}"))),
            None => return Err(leak(job.g, format_args!("no crate in scope owns head fact {id:?}"))),
        },
        TableRead::Names(_) | TableRead::Text { .. } | TableRead::Signature { .. }
        | TableRead::File { .. } | TableRead::Impls { .. } => coarse(job.members, names_read(job.view, id)),
    };
    Ok(Some(cell))
}

/// Collects per-module 128-bit `ModBloom` masks accumulated on `job.names` and `job.evals` for
/// `want`, projected to own-crate `InterfaceCell::ModNames` cells matching [`place_read`]
/// (foreign-crate reads stay on exact per-symbol `NameCell::Binding` / `NameCell::Module` cells
/// and therefore emit no `ModExports` Bloom edge).
fn cell_blooms(job: &JobCx<'_, '_, '_, '_, '_>, want: Want) -> Vec<(CellId, blaze_engine::ModBloom), Alloc<'static>> {
    let mut out: Vec<(CellId, blaze_engine::ModBloom), Alloc<'static>> = Vec::new_in(job.g);
    if !job.tracked.interface_reads {
        return out;
    }
    let own_prefix = want_crate_prefix(want);
    let mut push_one = |module: LibKey, bits: u128| {
        if bits == 0 {
            return;
        }
        let prefix = module.crate_prefix();
        if prefix != own_prefix {
            return;
        }
        if let Ok(at) = job.crate_scopes.binary_search_by_key(&prefix, |c| c.prefix) {
            if let Some(&sc) = job.crate_scopes.get(at) {
                if sc.is_member && sc.has_cells {
                    let cell = blaze_drive::cells::Cell(blaze_scope::names_cells::InterfaceCell::ModNames { module }.key());
                    out.push((CellId { of: sc.scope, cell }, blaze_engine::ModBloom(bits)));
                }
            }
        }
    };
    for recorder in [job.names, job.evals] {
        if let Err(why) = recorder.mod_blooms_of(want, &mut push_one) {
            job.tracked.refuse(leak(job.g, format_args!("recording head module blooms: {why}")));
            break;
        }
    }
    if out.len() > 1 {
        out.sort_unstable_by_key(|&(c, _)| c);
        out.dedup_by(|next, kept| {
            if next.0 != kept.0 {
                return false;
            }
            kept.1 = kept.1.union(next.1);
            true
        });
    }
    out
}

/// Emits every `(CellId, ModBloom)` filter recorded for `want` (both from its stored `HeadsOnce`
/// entry and from this worker's own `names`/`evals` recorders) so `HeadsStage` can attach exact
/// reader blooms to `Signature` tasks.
pub(crate) fn task_blooms(
    job: &JobCx<'_, '_, '_, '_, '_>,
    want: Want,
    push: &mut dyn FnMut(CellId, blaze_engine::ModBloom),
) {
    if !job.tracked.interface_reads {
        return;
    }
    if let Some(entry) = job.once.look(want) {
        for &(cell, bloom) in entry.blooms.iter() {
            push(cell, bloom);
        }
    }
    for (cell, bloom) in cell_blooms(job, want).into_iter() {
        push(cell, bloom);
    }
}

fn want_crate_prefix(want: Want) -> [u8; 8] {
    match want {
        Want::Adt(k) | Want::Head(k) | Want::Members(k) | Want::Impl(k) | Want::Fn(k) | Want::MemberFn(k, _) => k.crate_prefix(),
    }
}

/// Collects sorted, deduplicated crate prefixes (`[u8; 8]`) semantically referenced while freezing
/// head cell `want` (names/evals `TableRead::semantic_dep_prefix`, referenced `heads`, and `consts`).
fn cell_semantic_deps(
    job: &JobCx<'_, '_, '_, '_, '_>,
    want: Want,
    heads: &[Want],
    consts: &[(LibKey, u128)],
) -> Scratch<'static, [u8; 8]> {
    let mut out: Scratch<'static, [u8; 8]> = with alloc = job.g { Scratch::new() };
    let mut push = |prefix: [u8; 8]| {
        if prefix != [0u8; 8] {
            with alloc = job.g { out.push(prefix); }
        }
    };
    for recorder in [job.names, job.evals] {
        if let Err(why) = recorder.reads_of(want, &mut |r| {
            if let Some(p) = r.semantic_dep_prefix() {
                push(p);
            }
        }) {
            job.tracked.refuse(leak(job.g, format_args!("recording head semantic dependencies: {why}")));
            break;
        }
    }
    for &h in heads.iter() {
        push(want_crate_prefix(h));
    }
    for &(c, _) in consts.iter() {
        push(c.crate_prefix());
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// Emits every foreign crate prefix (`[u8; 8]`) semantically referenced while freezing `want`
/// (from both its stored `HeadsOnce` entry and this worker's own recorders).
pub(crate) fn task_semantic_deps(
    job: &JobCx<'_, '_, '_, '_, '_>,
    want: Want,
    own_prefix: [u8; 8],
    push: &mut dyn FnMut([u8; 8]),
) {
    if let Some(entry) = job.once.look(want) {
        for &p in entry.semantic_deps.iter() {
            if p != own_prefix && p != [0u8; 8] {
                push(p);
            }
        }
        for &h in entry.heads.iter() {
            let p = want_crate_prefix(h);
            if p != own_prefix && p != [0u8; 8] {
                push(p);
            }
        }
    }
    for p in cell_semantic_deps(job, want, &[], &[]).into_iter() {
        if p != own_prefix && p != [0u8; 8] {
            push(p);
        }
    }
}

/// Task `name`'s reads for its head `want`, frozen and in the table (module docs, "A TASK'S
/// READ LIST"), given to `push` (the caller sorts the task's list, engine_heads.rs `once_each`).
pub(crate) fn task_reads<'n, 's: 'n>(job: &JobCx<'_, '_, 'n, '_, '_>, owners: &mut Owners<'s>, want: Want, name: Name, push: &mut dyn FnMut(CellId)) -> Result<(), &'static str> {
    let Some(entry) = job.once.look(want) else {
        return Err("its head froze and is not in the request's table of heads (engine_heads_once.rs `HeadsOnce`)");
    };
    reads_from(job, owners, want, name, entry.reads, entry.heads, push)
}

/// Task `name`'s reads for its head `want`, whose own reads are `reads` and whose freeze read
/// `heads`, frozen or failed (lane HF1: a failed head's are its [`FailedEntry`]'s, followed as a
/// frozen one's), given to `push`.
fn reads_from<'n, 's: 'n>(
    job: &JobCx<'_, '_, 'n, '_, '_>,
    owners: &mut Owners<'s>,
    want: Want,
    name: Name,
    reads: &[CellId],
    heads: &[Want],
    push: &mut dyn FnMut(CellId),
) -> Result<(), &'static str> {
    let g = job.g;
    for id in reads.iter() {
        push(*id);
    }
    // Its task's own lookups in this job (its text, its `cell_of`): when another job froze it,
    // they are not in the entry.
    names_of(job, owners, job.names, want, push)?;
    if heads.is_empty() {
        return Ok(());
    }
    let mut seen: blaze_hash::HashSet<[u8; WANT_BYTES], Alloc<'static>> = blaze_hash::HashSet::with_capacity_in(heads.len() + 1, g);
    seen.insert(want_bytes(want));
    let mut next: Scratch<'static, Want> = with alloc = g { Scratch::with_capacity(heads.len()) };
    with alloc = g { next.extend_from_slice(heads); }
    while let Some(w) = next.pop() {
        if !seen.insert(want_bytes(w)) {
            continue;
        }
        if seen.len() > MOST_HEAD_READS {
            return Err("its head's freeze read more heads than a head task follows (engine_heads_once.rs `MOST_HEAD_READS`)");
        }
        // A CLOSED dependency's head (lane H9): its crate's `WHOLE` cell, and the read ends
        // there. Its head is a function of that crate's names and its closure's (all fetched
        // packs, named by the crate's key, which the scope name is of), so the one cell moves
        // whenever the head could.
        if let Keyed::Closed { scope, .. } = job.once.shared.keyed(w) {
            push(CellId { of: scope, cell: WHOLE });
            continue;
        }
        let id = head_cell_id(w);
        // A member entry publishes the result for this exact unit, including a failed
        // head's reason. The engine revisits its readers when that result moves.
        match owners.place(job.records, &id, g) {
            Some(HeadAt::Cell { cell, .. }) if cell.of == name => continue,
            Some(HeadAt::Cell { cell, .. }) => {
                push(cell);
                continue;
            }
            // A dependency's head: its cover, the crates' `WHOLE` cells it and every head it read
            // were frozen from, made once a request ([`cover`]); never walked again by each reader.
            Some(HeadAt::Dependency(_)) => {
                let made = cover(job, owners, w)?;
                for id in made.cells.iter() {
                    push(*id);
                }
                with alloc = g { next.extend_from_slice(made.members); }
                continue;
            }
            // A head no head task holds (its reader is refused by name, `HeadAt::Unlisted`): its
            // crate's record whole. A body's own item is never a head task's read
            // (engine_heads.rs `heads_of`, as it placed them before this file).
            Some(HeadAt::OfTheBody(scope) | HeadAt::Unlisted { scope, .. }) => push(CellId { of: scope, cell: WHOLE }),
            None => return Err(leak(g, format_args!("no crate owns the head {w:?} read by {want:?}"))),
        }
        // Frozen or failed (lane HF1): a failed need's reads are its reader's as a frozen one's.
        let Some((read, read_heads)) = job.once.read_of(w) else {
            return Err("a head its head's freeze read is not in the request's table of heads (engine_heads_once.rs `reads_from`)");
        };
        for id in read.iter() {
            push(*id);
        }
        with alloc = g { next.extend_from_slice(read_heads); }
    }
    Ok(())
}

/// Dependency head `w`'s [`Cover`]: the table's when a head task made it before, else walked
/// here through the entries of every head it read, transitively (each once), and kept for every
/// later reader ([`HeadsOnce::put_cover`]: equal whoever makes it, as the entries only insert).
/// A head the walk places as no dependency's (a member's, one of no crate of the records) is
/// handed back in `members`, for the reader to place itself. Such covers stay local.
fn cover<'j, 'n, 's: 'n>(job: &JobCx<'j, '_, 'n, '_, '_>, owners: &mut Owners<'s>, w: Want) -> Result<Cover<'j>, &'static str> {
    if let Some(held) = job.once.cover_of(w) {
        return Ok(held);
    }
    let g = job.g;
    let mut cells: Scratch<'static, CellId> = with alloc = g { Scratch::new() };
    let mut members: Scratch<'static, Want> = with alloc = g { Scratch::new() };
    let mut seen: blaze_hash::HashSet<[u8; WANT_BYTES], Alloc<'static>> = blaze_hash::HashSet::new_in(g);
    let mut next: Scratch<'static, Want> = with alloc = g { Scratch::new() };
    with alloc = g { next.push(w); }
    while let Some(x) = next.pop() {
        if !seen.insert(want_bytes(x)) {
            continue;
        }
        if seen.len() > MOST_COVER_HEADS {
            return Err("a dependency head it read reaches more heads than a cover walks (engine_heads_once.rs `MOST_COVER_HEADS`)");
        }
        // A closed dependency's head met by the walk (lane H9): its crate's `WHOLE`, not followed.
        if let Keyed::Closed { scope, .. } = job.once.shared.keyed(x) {
            with alloc = g { cells.push(CellId { of: scope, cell: WHOLE }); }
            continue;
        }
        match owners.place(job.records, &head_cell_id(x), g) {
            Some(HeadAt::Dependency(scope)) => with alloc = g { cells.push(CellId { of: scope, cell: WHOLE }) },
            None | Some(HeadAt::Cell { .. } | HeadAt::OfTheBody(_) | HeadAt::Unlisted { .. }) => {
                with alloc = g { members.push(x); }
                continue;
            }
        }
        // A head another reader covered already: its cover whole (a kept cover has no members).
        if x != w {
            if let Some(held) = job.once.cover_of(x) {
                with alloc = g { cells.extend_from_slice(held.cells); }
                with alloc = g { next.extend_from_slice(held.members); }
                continue;
            }
        }
        let Some((read, read_heads)) = job.once.read_of(x) else {
            return Err("a head a dependency head's freeze read is not in the request's table of heads (engine_heads_once.rs `cover`)");
        };
        with alloc = g { cells.extend_from_iter(read.iter().map(|id| coarse(job.members, *id))); }
        with alloc = g { next.extend_from_slice(read_heads); }
    }
    cells.sort_unstable();
    cells.dedup();
    members.sort_unstable_by_key(|one| want_bytes(*one));
    members.dedup();
    job.once.local.remember_cover(w, Cover { cells: &cells, members: &members })
        .map_err(|e| leak(g, format_args!("{e}")))
}

/// Head `want` frozen ALONE, over a source and recorders of its own, as every head was before
/// the job's one source: the [`Sources::Head`] strategy only (rule 78; lane HF1: never called by
/// [`Sources::Job`], module docs "A HEAD THAT DOES NOT FREEZE"): its result and its reads,
/// every names cell its freeze consulted and the cell of each head it read, transitively.
#[cfg(test)]
fn alone<'n, 's: 'n>(job: &JobCx<'_, '_, 'n, '_, '_>, owners: &mut Owners<'s>, want: Want, task: &Task, push: &mut dyn FnMut(CellId), failed: &mut Option<&'static str>) -> Result<HeadDone<'static>, Cause> {
    let g = job.g;
    let name = task.planned.name;
    let recorder = Recorder::new(RecorderOpts { alloc: g });
    let names = job.base.reading_into(&recorder);
    // The evaluator reads through a recorder of its own (engine_head_consts.rs).
    let evaluated = Recorder::new(RecorderOpts { alloc: g });
    let bump = job.frame.alloc(blaze_own::Erased::new(job.frame)).bump();
    let prepared = PreparedStretch::new(StretchBump::from_stretch(bump));
    let mut consts = HeadConsts::over_prepared(job.base.reading_into(&evaluated), job.index, prepared).with_sources(job.sources);
    let data_mark = job.texts.data.borrow().len();
    job.once.shared.alone.fetch_add(1, Ordering::Relaxed);
    let mut source = SeededHeads::new(SeededHeadsOpts { names, sized: job.sized, pointers: job.pointers, frame: job.frame, scratch: g, alloc: g, consts: Some(&mut consts as &mut dyn ConstValues<'_>), known: None, owners: None });
    let made = head_task_with_key(names, &mut source, want, task.key, g);
    match data_read_cells(job, data_mark) {
        Some(cells) => {
            for &id in cells.iter() {
                push(id);
            }
        }
        None => {
            failed.get_or_insert(UNPLANNED_DATA_CELL);
        }
    }
    let result = head_result(job, &source, want, made);
    // Every head its freeze read, through the heads they read in turn, and each constant whose
    // value a cell it read holds.
    let mut seen: Scratch<'static, Want> = with alloc = g { Scratch::new() };
    let mut next: Scratch<'static, Want> = with alloc = g { Scratch::new() };
    let mut values: Scratch<'static, LibKey> = with alloc = g { Scratch::new() };
    with alloc = g { next.push(want); }
    while let Some(w) = next.pop() {
        if seen.contains(&w) {
            continue;
        }
        if seen.len() >= MOST_HEAD_READS {
            failed.get_or_insert("its head's freeze read more heads than a head task follows (engine_heads_once.rs `MOST_HEAD_READS`)");
            break;
        }
        with alloc = g { seen.push(w); }
        let pointers = (job.pointer_reads)(w).map_err(|why| {
            failed.get_or_insert(why);
            Cause::new(crate::engine_head_notes::RootKind::Engine, why)
        })?;
        for &id in pointers {
            push(id);
        }
        if let Ok((_, read)) = source.cell(w) {
            with alloc = g { next.extend_from_iter(read.heads.iter().copied()); }
            with alloc = g { values.extend_from_iter(read.consts.iter().map(|(c, _)| *c)); }
        } else if let Some((_, heads)) = source.failure(w) {
            with alloc = g { next.extend_from_slice(heads); }
        }
    }
    job.once.shared.lowered.fetch_add(u64::from(source.lowered.saturating_add(source.eval_lowered)), Ordering::Relaxed);
    drop(source);
    // What evaluating its constants read (engine_head_consts.rs, module docs).
    if consts.asked > 0 {
        job.once.shared.evaluated.fetch_add(consts.asked, Ordering::Relaxed);
        match evaluated.finish() {
            Ok(read) => {
                for one in read.iter() {
                    match place_read(job, owners, want, *one) {
                        Ok(Some(id)) => push(id),
                        Ok(None) => {}
                        Err(why) => {
                            failed.get_or_insert(why);
                        }
                    }
                }
            }
            Err(_) => {
                failed.get_or_insert("its constants' evaluation read more names cells than the recorder holds (front2 tables/recorder.rs)");
            }
        }
    }
    values.sort_unstable();
    values.dedup();
    for c in values.iter() {
        match text_cell(job.records, job.subjects, *c) {
            Ok(Some(id)) => push(id),
            // A builtin type: no text, no cell (`text_cell`).
            Ok(None) => {}
            Err(unplaced) => {
                let shown = UnplacedIn { unplaced: &unplaced, crates: job.crates };
                failed.get_or_insert_with(|| leak(g, format_args!("a constant its head holds is of no crate of its scope: {shown}")));
            }
        }
    }
    for w in seen.iter().filter(|w| **w != want) {
        let id = head_cell_id(*w);
        push(match owners.place(job.records, &id, g) {
            Some(HeadAt::Cell { cell, .. }) if cell.of == name => continue,
            Some(HeadAt::Cell { cell, .. }) => cell,
            Some(HeadAt::Dependency(scope) | HeadAt::OfTheBody(scope) | HeadAt::Unlisted { scope, .. }) => CellId { of: scope, cell: WHOLE },
            None => {
                failed.get_or_insert_with(|| leak(g, format_args!("no crate owns the head {w:?} read by {want:?}")));
                continue;
            }
        });
    }
    match recorder.finish() {
        Ok(read) => {
            for one in read.iter() {
                match place_read(job, owners, want, *one) {
                    Ok(Some(id)) => push(id),
                    Ok(None) => {}
                    Err(why) => {
                        failed.get_or_insert(why);
                    }
                }
            }
        }
        Err(_) => {
            failed.get_or_insert("its head read more names cells than the recorder holds (front2 tables/recorder.rs)");
        }
    }
    result
}

/// Whether reads were offered to `recorder` with no owner, or past its caps (a job's whole
/// recorder refused): the reason every task of the job fails for (rule 3).
pub(crate) fn job_refusal(names: &OwnedRecorder<'_>, evals: &OwnedRecorder<'_>, g: Alloc<'static>) -> Option<&'static str> {
    names.broken().or(evals.broken()).map(|why| leak(g, format_args!("its job's recorder of reads: {why}")))
}

#[cfg(test)]
mod slab_tests {
    use super::{
        AtomicU32, Cause, CellId, CliError, Conflict, ConstAnswer, ContentId, Cover, CrateItemKey, Cx,
        DependencyFinder, Difference, Entry, FailedEntry, Frame, Globals, HeadRecords, HeadsOnce,
        KEY_BYTES, Key, Keyed, Known, KnownClaim, KnownHeads, LibKey, LocalHeads, MOST_CELLS, Name,
        OnceConsts, OnceError, OncePlant, Ordering, Pointers, PreparedStretch, Put, Recorder,
        RecorderOpts, Records, ShardOutcomes, SharedAlloc, SliceRef, SliceSlab, Sources, StretchBump,
        TableRead, Tables, Vec, WHOLE, Want, eval_unit, project_head_interface_cell, publish_head,
        want_bytes,
    };
    use core::convert::Infallible;
    use core::num::NonZeroU32;
    use bstd::task::Class;

    #[test]
    fn once_consts_prepares_once_per_stretch() {
        use blaze_ladder::front2::source::{Load, LoadedExpansion, Log};
        use blaze_ladder::front2::tables::view::TablesOpts;
        use blaze_own::Erased;

        struct Empty;
        impl<'n> Load<'n> for Empty {
            fn names(&self, _: usize) -> Option<&'n [u8]> { None }
            fn items(&self, _: usize) -> Option<&'n [u8]> { None }
            fn file(&self, _: usize, _: blaze_scope::package_path::PackagePath<'_>) -> Option<&'n str> { None }
            fn expansion(&self, _: usize, _: LibKey) -> Option<LoadedExpansion<'n>> { None }
        }

        let heap = blaze_own::testing::heap();
        let once = HeadsOnce::new(heap, OncePlant::Rule, Sources::Job);
        let frame = Frame::new(blaze_mem::Tag::Infer).expect("stretch");
        let erased = Erased::new(&frame);
        let fixture = Frame::new(blaze_mem::Tag::Infer).expect("records");
        let alloc = fixture.alloc(Erased::new(&fixture)).handle();
        let log = fixture.alloc(Log::new(&[], alloc));
        let records = fixture.alloc(Records::new(&[], &Empty, log, &fixture, alloc));
        let reads = Recorder::new(RecorderOpts { alloc: heap.alloc() });
        let base = Tables::new(TablesOpts { records, impls: None, lang_crates: &[], reads: &reads });
        let index = crate::engine_head_consts::lang_index(base, &reads, &[]).expect("lang index");

        // Measure one table from the same initial alignment as the evaluator's stretch.
        let control = Frame::new(blaze_mem::Tag::Infer).expect("control");
        let control_alloc = Erased::new(&control);
        let _one = PreparedStretch::new(StretchBump::from_stretch(control_alloc.bump()));
        let before = frame.used();
        let mut consts = OnceConsts::new(base, &reads, &index, erased.bump(), &frame, &once, [0; 8]);
        assert_eq!(frame.used(), before);
        let first = consts.prepared().as_prepares();
        let after = frame.used();
        assert!(after > before);
        assert_eq!(after, control.used());
        for _ in 0..256 {
            assert!(core::ptr::eq(first, consts.prepared().as_prepares()));
        }
        assert_eq!(frame.used(), after);
    }

    #[test]
    fn sharded_slice_slab_round_trips_across_concurrent_workers() {
        let heap = blaze_own::testing::heap();
        let alloc = heap.shared();
        let slab: SliceSlab<u32> = SliceSlab::new(alloc);
        let slab_ref = &slab;

        // Empty slice maps to SliceRef(0) regardless of shard hint.
        for shard in [0u64, 1, 63, 127, u64::MAX] {
            let empty_ref = slab_ref.push(shard, &[]).expect("empty push");
            assert_eq!(empty_ref, SliceRef(0));
            assert!(slab_ref.get(empty_ref).is_empty());
        }

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(29, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 8 << 20).expect("root context");
        let scope = cx.scope();
        scope.narrow_workers(NonZeroU32::new(8).expect("nonzero"), Class::Foreground);

        const WORKERS: usize = 8;
        const ITEMS_PER_WORKER: usize = 320;
        let mut handles = Vec::with_capacity_in(WORKERS, cx.frame());
        for w in 0..WORKERS {
            handles.push(scope.may_overlap("slice slab test worker", 64 << 10, move |_cx: &Cx| {
                let mut pairs: Vec<(SliceRef, u32, usize), SharedAlloc<'static>> = Vec::with_capacity_in(ITEMS_PER_WORKER, alloc);
                let mut buf = [0u32; 8];
                for i in 0..ITEMS_PER_WORKER {
                    let seed = u32::try_from(w * ITEMS_PER_WORKER + i).expect("small seed");
                    let len = (i % 8) + 1;
                    for (k, slot) in buf[..len].iter_mut().enumerate() {
                        *slot = seed.wrapping_mul(31).wrapping_add(u32::try_from(k).expect("small k"));
                    }
                    // Exercise all 128 shards including shard 0 and wraparound hints.
                    let hint = u64::from(seed).wrapping_mul(0x9e37_79b9_7f4a_7c15);
                    let r = slab_ref.push(hint, &buf[..len]).expect("slab push");
                    assert_ne!(r, SliceRef(0), "non-empty slice must produce non-zero SliceRef");
                    pairs.push((r, seed, len));
                }
                Ok::<_, Infallible>(pairs)
            }));
        }

        let mut all_pairs: Vec<(SliceRef, u32, usize), SharedAlloc<'static>> = Vec::with_capacity_in(WORKERS * ITEMS_PER_WORKER, alloc);
        for h in handles.into_iter() {
            all_pairs.extend(h.join(&cx).expect("join slab worker"));
        }
        scope.join(&cx).expect("join slab scope");

        assert_eq!(all_pairs.len(), WORKERS * ITEMS_PER_WORKER);
        for &(r, seed, len) in all_pairs.iter() {
            let got = slab_ref.get(r);
            assert_eq!(got.len(), len);
            for (k, &val) in got.iter().enumerate() {
                let expected = seed.wrapping_mul(31).wrapping_add(u32::try_from(k).expect("small k"));
                assert_eq!(val, expected, "corrupted slice for seed={seed}, ref={r:?}");
            }
        }
    }

    #[test]
    fn heads_once_o1_counters_match_map_lengths_on_duplicate_puts() {
        let heap = blaze_own::testing::heap();
        let table: HeadsOnce = HeadsOnce::new(heap, OncePlant::Rule, Sources::Job);
        let key_a = LibKey(ContentId([1u8; 32]));
        let key_b = LibKey(ContentId([2u8; 32]));
        let want_a = Want::Fn(key_a);
        let want_b = Want::Fn(key_b);
        let out = ContentId::of("test heads_once_o1", b"a");
        let entry_a = Entry { want: want_a, member: true, bytes: b"hello", out, reads: &[], blooms: &[], semantic_deps: &[], heads: &[], consts: &[], record: None };
        let entry_b = Entry { want: want_b, member: false, bytes: b"world", out, reads: &[], blooms: &[], semantic_deps: &[], heads: &[], consts: &[], record: None };
        assert_eq!(table.put(entry_a), Ok(Put::Kept));
        assert_eq!(table.put(entry_a), Ok(Put::Twice));
        assert_eq!(table.put(entry_b), Ok(Put::Kept));
        assert_eq!(table.cells_count.load(Ordering::Relaxed), 2);
        assert_eq!(table.cells.len(), 2);

        let cover_a = Cover { cells: &[], members: &[] };
        let _ = table.put_cover(want_b, cover_a).expect("first cover");
        let _ = table.put_cover(want_b, cover_a).expect("duplicate cover");
        assert_eq!(table.covers_count.load(Ordering::Relaxed), 1);
        assert_eq!(table.covers.len(), 1);
    }

    struct EmptyHeadRecords;

    impl HeadRecords for EmptyHeadRecords {
        fn record(&self, _key: Key) -> Result<Option<&[u8]>, crate::engine_seeds::Unreadable> {
            Ok(None)
        }
    }

    fn make_lib_key(prefix: [u8; 8], tail: u8) -> LibKey {
        let mut bytes = [0u8; 32];
        bytes[..8].copy_from_slice(&prefix);
        bytes[31] = tail;
        LibKey(ContentId(bytes))
    }

    fn make_crate_key(prefix: [u8; 8]) -> CrateItemKey {
        let mut bytes = [0u8; 32];
        bytes[..8].copy_from_slice(&prefix);
        CrateItemKey(ContentId(bytes))
    }

    struct CountedRecords {
        key: Key,
        record: Vec<u8, SharedAlloc<'static>>,
        opens: AtomicU32,
        decodes: AtomicU32,
    }

    impl HeadRecords for CountedRecords {
        fn record(&self, key: Key) -> Result<Option<&[u8]>, crate::engine_seeds::Unreadable> {
            assert_eq!(self.key, key);
            self.opens.fetch_add(1, Ordering::Relaxed);
            Ok((!self.record.is_empty()).then_some(&self.record[..]))
        }

        fn head<'b>(&self, bytes: &'b [u8], names_at: Key, cell: Want) -> Result<&'b [u8], &'static str> {
            self.decodes.fetch_add(1, Ordering::Relaxed);
            crate::engine_seeds::dependency_head(bytes, names_at, cell)
        }
    }

    fn counted_dependency() -> (HeadsOnce<CountedRecords>, Globals, Want) {
        let heap = blaze_own::testing::heap();
        let tool = blaze_drive::Tool(ContentId::of("dependency probe test", b"tool"));
        let prefix = *b"probe001";
        let cell = Want::Fn(make_lib_key(prefix, 7));
        let names = Key(ContentId::of("dependency probe test", b"names"));
        let mut crates = std::vec::Vec::new_in(heap.shared());
        crates.push(crate::engine_seeds::CrateAt {
            prefix, key: make_crate_key(prefix), names_at: Some(names), member: false, closed: true, toolchain: false,
        });
        let mut globals = Globals::new("aarch64-apple-darwin", tool, heap);
        globals.probe_empty(&crates);
        let mut record = Vec::new_in(heap.shared());
        record.extend_from_slice(&names.0.0);
        record.extend_from_slice(b"BZFZ");
        record.extend_from_slice(&blaze_ladder::front2::tables::head::VERSION.to_le_bytes());
        record.extend_from_slice(&want_bytes(cell));
        record.extend_from_slice(&0u32.to_le_bytes());
        let records = CountedRecords {
            key: crate::engine_seeds::dependency_key(names, cell, tool),
            record, opens: AtomicU32::new(0), decodes: AtomicU32::new(0),
        };
        let mut table = HeadsOnce::empty(heap, OncePlant::Rule, Sources::Job);
        table.find_dependencies(DependencyFinder::new(records, crates, tool));
        table.with_globals(&globals);
        (table, globals, cell)
    }

    #[test]
    fn concurrent_borrowed_hits_open_and_decode_once_per_snapshot() {
        let (mut table, _, cell) = counted_dependency();
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(42, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 8 << 20).expect("root context");
        for generation in 1..=2 {
            let scope = cx.scope();
            scope.narrow_workers(NonZeroU32::new(4).expect("nonzero"), Class::Foreground);
            let shared = &table;
            let mut handles = Vec::new_in(cx.frame());
            for _ in 0..4 {
                handles.push(scope.may_overlap("dependency reader", 64 << 10, move |_cx: &Cx| {
                    let first = shared.found_by_key(cell).expect("stored dependency");
                    let raw = &shared.deps.as_ref().expect("finder").records.record[KEY_BYTES..];
                    assert_eq!(first, raw);
                    assert_ne!(first.as_ptr(), raw.as_ptr());
                    for _ in 0..16 {
                        assert!(core::ptr::eq(first, shared.found_by_key(cell).expect("cached dependency")));
                    }
                    Ok::<_, Infallible>(())
                }));
            }
            for handle in handles {
                handle.join(&cx).expect("join reader");
            }
            scope.join(&cx).expect("join readers");
            let records = &table.deps.as_ref().expect("finder").records;
            assert_eq!(records.opens.load(Ordering::Relaxed), 1);
            assert_eq!(records.decodes.load(Ordering::Relaxed), 1);
            assert_eq!(table.counts().deps_found, generation);
            assert_eq!(table.counts().bytes_held, u64::from(generation) * u64::try_from(records.record.len() - KEY_BYTES).expect("record length fits u64"));
            assert_eq!(table.looked_count.load(Ordering::Relaxed), 1);
            if generation == 1 {
                table.committed(CountedRecords {
                    key: records.key, record: records.record.clone(),
                    opens: AtomicU32::new(0), decodes: AtomicU32::new(0),
                });
            }
        }
    }

    #[test]
    fn bad_names_prefix_faults_even_when_the_lookup_cache_is_full() {
        for full in [false, true] {
            let (mut table, _, cell) = counted_dependency();
            table.deps.as_mut().expect("finder").records.record[0] ^= 1;
            if full {
                table.looked_count.store(MOST_CELLS, Ordering::Relaxed);
            }
            assert!(table.found_by_key(cell).is_none());
            let why = table.dependency_fault().expect("failed dependency read");
            let outcomes = ShardOutcomes::new(table.heap.shared());
            let memo = outcomes.memo().expect("exclusive shard writer");
            let cause = Cause::new(crate::engine_head_notes::RootKind::Head, "missing dependency");
            let failed = FailedEntry { want: cell, cause, needs: None, reads: &[], heads: &[] };
            assert_eq!(publish_head(&memo, &|| table.dependency_fault(), Err(failed), table.heap.alloc()), Err(why));
            assert!(memo.get(cell).is_none());
            assert!(table.found_by_key(cell).is_none());
            let records = &table.deps.as_ref().expect("finder").records;
            assert_eq!(records.opens.load(Ordering::Relaxed), if full { 2 } else { 1 });
        }
    }

    #[test]
    fn absent_snapshot_hit_is_rechecked_against_newly_mounted_heads() {
        let (mut table, mut globals, cell) = counted_dependency();
        let Keyed::Closed { key, names_at, .. } = table.keyed(cell) else { panic!("expected closed crate") };
        let bytes = core::mem::replace(
            &mut table.deps.as_mut().expect("finder").records.record,
            Vec::new_in(table.heap.shared()),
        );
        let payload = &bytes[KEY_BYTES..];
        assert_eq!(table.found_by_key(cell), None);
        let mut collision = key;
        collision.0.0[31] ^= 1;
        match globals.seal(&[(collision, names_at, payload)]) {
            Err(CliError::Text { what }) => assert_eq!(what, "a sealed dependency head has the wrong full record key"),
            Err(error) => panic!("unexpected collision error: {error}"),
            Ok(()) => panic!("sealed a head under a different full key"),
        }
        globals.seal(&[(key, names_at, payload)]).expect("seal new generation");
        assert!(globals.get(names_at, collision).is_none(), "same fingerprint, different full key");
        match globals.seal(&[(key, names_at, b"conflicting")]) {
            Err(CliError::Text { what }) => assert_eq!(what, "two dependency heads with the same key have unequal bytes"),
            Err(error) => panic!("unexpected conflict error: {error}"),
            Ok(()) => panic!("sealed conflicting bytes under one key"),
        }
        assert_eq!(table.found_by_key(cell), None, "old view is immutable");
        table.with_globals(&globals);
        assert_eq!(table.found_by_key(cell), Some(payload));
        let records = &table.deps.as_ref().expect("finder").records;
        assert_eq!(records.opens.load(Ordering::Relaxed), 1);
        assert_eq!(records.decodes.load(Ordering::Relaxed), 0);
    }

    fn make_closed_table(heap: &'static blaze_own::Heap) -> (HeadsOnce<EmptyHeadRecords>, [u8; 8], [u8; 8], [u8; 8]) {
        let core_p = *b"core0001";
        let dep_p = *b"dep00002";
        let mem_p = *b"member03";
        let shared = heap.shared();
        let mut crates = std::vec::Vec::with_capacity_in(3, shared);
        crates.push(crate::engine_seeds::CrateAt {
            prefix: core_p,
            key: make_crate_key(core_p),
            names_at: Some(Key(ContentId::of("test names core", b"core"))),
            member: false,
            closed: true,
            toolchain: true,
        });
        crates.push(crate::engine_seeds::CrateAt {
            prefix: dep_p,
            key: make_crate_key(dep_p),
            names_at: Some(Key(ContentId::of("test names dep", b"dep"))),
            member: false,
            closed: true,
            toolchain: false,
        });
        crates.push(crate::engine_seeds::CrateAt {
            prefix: mem_p,
            key: make_crate_key(mem_p),
            names_at: Some(Key(ContentId::of("test names mem", b"mem"))),
            member: true,
            closed: false,
            toolchain: false,
        });
        crates.sort_unstable_by_key(|c| c.prefix);
        let mut table: HeadsOnce<EmptyHeadRecords> = HeadsOnce::empty(heap, OncePlant::Rule, Sources::Job);
        table.find_dependencies(DependencyFinder::new(EmptyHeadRecords, crates, blaze_drive::Tool(ContentId::of("test tool", b"v1"))));
        (table, core_p, dep_p, mem_p)
    }

    #[test]
    fn concurrent_head_misses_lower_locally_and_merge_without_claims() {
        let heap = blaze_own::testing::heap();
        let table = HeadsOnce::new(heap, OncePlant::Rule, Sources::Job);
        let want = Want::Fn(make_lib_key(*b"member03", 1));
        let dep = Want::Fn(make_lib_key(*b"member03", 2));
        let bytes = b"BZFZ-worker";
        let out = ContentId::of("test worker head", bytes);
        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(41, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 8 << 20).expect("root context");
        let scope = cx.scope();
        scope.narrow_workers(NonZeroU32::new(8).expect("nonzero"), Class::Foreground);
        let table_ref = &table;
        let mut handles = Vec::with_capacity_in(8, cx.frame());
        for _ in 0..8 {
            handles.push(scope.may_overlap("head shard", 64 << 10, move |_cx: &Cx| {
                let outcomes = ShardOutcomes::new(heap.shared());
                {
                    let memo = outcomes.memo().expect("exclusive shard writer");
                    assert!(matches!(table_ref.known_or_claim(want, &[dep]), KnownClaim::Freeze(None)));
                    assert!(matches!(table_ref.known_or_claim(dep, &[want]), KnownClaim::Freeze(None)));
                    assert!(matches!(memo.known(table_ref, want), Known::Freeze));
                    let heads = [dep];
                    let entry = Entry { want, member: true, bytes, out, reads: &[], blooms: &[], semantic_deps: &[], heads: &heads, consts: &[], record: None };
                    memo.put(entry).expect("local freeze");
                    assert!(matches!(memo.known(table_ref, want), Known::Bytes(got) if got == bytes));
                    assert!(table_ref.look(want).is_none());
                }
                Ok::<_, Infallible>(outcomes)
            }));
        }
        let mut results = Vec::with_capacity_in(handles.len(), cx.frame());
        for handle in handles.into_iter() {
            results.push(handle.join(&cx).expect("join shard"));
        }
        scope.join(&cx).expect("join scope");
        assert!(table.look(want).is_none());
        results.reverse();
        for shard in results.into_iter() {
            shard.commit(&table).expect("equal shard outcomes");
        }
        let held = table.look(want).expect("merged head");
        assert_eq!(held.bytes, bytes);
        assert_eq!(held.heads, &[dep]);
        assert_eq!(table.next_flight_token.load(Ordering::Relaxed), 0);
        let counts = table.counts();
        assert_eq!((counts.cells, counts.twice, counts.flight_waits, counts.flight_timeouts), (1, 7, 0, 0));
    }

    #[test]
    fn public_and_private_shards_agree_on_recursive_owner_and_closed_puts_in_either_order() {
        let heap = blaze_own::testing::heap();
        let owner = *b"member03";
        let alias = Want::Head(make_lib_key(owner, 1));
        let read = CellId { of: Name::file(b"src/types.rs"), cell: WHOLE };
        let common = Entry {
            want: alias, member: true, bytes: b"alias", out: ContentId::of("head test", b"alias"),
            reads: &[read], blooms: &[(read, blaze_engine::ModBloom(3))], semantic_deps: &[*b"extern01"],
            heads: &[], consts: &[(make_lib_key(owner, 2), 17)], record: None,
        };
        let shards = [ShardOutcomes::new(heap.shared()), ShardOutcomes::new(heap.shared())];
        let forward = HeadsOnce::new(heap, OncePlant::Rule, Sources::Job);
        let reverse = HeadsOnce::new(heap, OncePlant::Rule, Sources::Job);
        // Both tasks recursively freeze the same private alias, one through
        // a downstream holder. No provisional result escapes a worker.
        for (shard, caller, tail) in [(&shards[0], *b"member04", 3u8), (&shards[1], owner, 4u8)] {
            let memo = shard.memo().expect("exclusive shard writer");
            let unit = eval_unit(caller, Some((alias, false)));
            assert_eq!(unit, owner);
            memo.put(Entry { consts: &[(make_lib_key(unit, 2), 17)], ..common }).expect("recursive alias");
            let bytes = [tail];
            let out = ContentId::of("head test", &bytes);
            let closed = Want::Head(make_lib_key(*b"extern01", tail));
            memo.put(Entry {
                want: closed, member: false, bytes: &bytes, out,
                reads: &[], blooms: &[], semantic_deps: &[], heads: &[], consts: &[],
                record: Some((Key(out), Key(ContentId([9; 32])))),
            }).expect("closed dependency");
            memo.put(Entry {
                want: Want::Fn(make_lib_key(caller, tail)), bytes: &bytes, out,
                heads: &[closed, alias], ..common
            }).expect("root");
        }
        assert!(forward.look(alias).is_none() && reverse.look(alias).is_none());
        for shard in &shards {
            shard.commit(&forward).expect("public first");
        }
        for shard in shards.iter().rev() {
            shard.commit(&reverse).expect("private first");
        }
        assert_eq!(forward.look(alias), Some(common));
        assert_eq!(reverse.look(alias), Some(common));
        for (caller, tail) in [(*b"member04", 3u8), (owner, 4u8)] {
            for want in [Want::Fn(make_lib_key(caller, tail)), Want::Head(make_lib_key(*b"extern01", tail))] {
                let held = forward.look(want).expect("committed head");
                assert_eq!(held.bytes, &[tail]);
                assert_eq!(reverse.look(want), Some(held));
            }
        }
        let puts = forward.pending_puts(heap.alloc());
        assert_eq!(puts.len(), 2);
        assert!(puts[0].0 < puts[1].0);
        assert_eq!(puts.as_slice(), reverse.pending_puts(heap.alloc()).as_slice());
    }

    #[test]
    fn opposite_shard_outcomes_name_the_refused_write_and_failure() {
        let heap = blaze_own::testing::heap();
        let cell = Want::Fn(make_lib_key(*b"member03", 1));
        let needs = Some(Want::Head(make_lib_key(*b"member03", 2)));
        let cause = Cause::new(crate::engine_head_notes::RootKind::Head, "unresolved field type");
        let failed = ShardOutcomes::new(heap.shared());
        failed.memo().expect("exclusive shard writer").insert(Err(FailedEntry { want: cell, cause, needs, reads: &[], heads: &[] })).expect("failed shard");
        let frozen = ShardOutcomes::new(heap.shared());
        frozen.memo().expect("exclusive shard writer").put(Entry {
            want: cell, member: true, bytes: b"bytes", out: ContentId::of("opposite outcomes", b"bytes"),
            reads: &[], blooms: &[], semantic_deps: &[], heads: &[], consts: &[], record: None,
        }).expect("frozen shard");
        for (first, second, direction, operation) in [
            (&failed, &frozen, Conflict::Put, "`HeadsOnce::put`"),
            (&frozen, &failed, Conflict::PutFailed, "`HeadsOnce::put_failed`"),
        ] {
            let table: HeadsOnce = HeadsOnce::new(heap, OncePlant::Rule, Sources::Job);
            first.commit(&table).expect("first outcome");
            let error = second.commit(&table).expect_err("opposite outcomes must conflict");
            assert_eq!(error, OnceError::FrozenAndFailed { cell, direction, cause, needs });
            let message = blaze_own::text::format(heap.alloc(), format_args!("{error}"));
            assert!(message.contains(operation) && message.contains(cause.words) && message.contains("rule 21"));
        }
    }

    #[test]
    fn duplicate_outcomes_must_agree_on_all_metadata() {
        let heap = blaze_own::testing::heap();
        let table = HeadsOnce::new(heap, OncePlant::Rule, Sources::Job);
        let key = make_lib_key(*b"member03", 1);
        let want = Want::Fn(key);
        let dep = Want::Fn(make_lib_key(*b"member03", 2));
        let read = CellId { of: Name::file(b"src/lib.rs"), cell: WHOLE };
        let out = ContentId::of("test metadata", b"bytes");
        let entry = Entry { want, member: true, bytes: b"bytes", out, reads: &[], blooms: &[], semantic_deps: &[], heads: &[], consts: &[], record: None };
        assert_eq!(table.put(entry), Ok(Put::Kept));
        for (fields, other) in [
            ("member", Entry { member: false, ..entry }),
            ("bytes", Entry { bytes: b"changed", ..entry }),
            ("out", Entry { out: ContentId::of("test metadata", b"changed"), ..entry }),
            ("reads", Entry { reads: &[read], ..entry }),
            ("blooms", Entry { blooms: &[(read, blaze_engine::ModBloom(1))], ..entry }),
            ("semantic_deps", Entry { semantic_deps: &[*b"member04"], ..entry }),
            ("heads", Entry { heads: &[dep], ..entry }),
            ("consts", Entry { consts: &[(key, 5)], ..entry }),
            ("record", Entry { record: Some((Key(out), Key(out))), ..entry }),
            ("reads, heads", Entry { reads: &[read], heads: &[dep], ..entry }),
        ] {
            let error = table.put(other).expect_err("unequal freeze");
            let OnceError::Unequal { cell, difference } = error else { panic!("wrong refusal {error}") };
            assert_eq!(cell, want);
            assert_eq!(blaze_own::text::format(heap.alloc(), format_args!("{difference}")).as_str(), fields);
            let message = blaze_own::text::format(heap.alloc(), format_args!("{error}"));
            assert!(message.contains("want=046d656d6265723033000000000000000000000000000000000000000000000001"));
        }
        assert_eq!(table.look(want), Some(entry));
        let shard = ShardOutcomes::new(heap.shared());
        let changed = Entry { reads: &[read], ..entry };
        let mismatch = OnceError::Unequal { cell: want, difference: Difference::between(entry, changed) };
        {
            let memo = shard.memo().expect("exclusive shard writer");
            memo.put(changed).expect("first local outcome");
            assert_eq!(memo.put(entry), Err(mismatch));
        }
        assert_eq!(shard.commit(&table), Err(mismatch));
        assert_eq!(table.look(want), Some(entry));
        let cause = Cause::new(crate::engine_head_notes::RootKind::Head, "failed");
        let failure = FailedEntry { want: dep, cause, needs: None, reads: &[], heads: &[] };
        assert_eq!(table.put_failed(failure), Ok(Put::Kept));
        for other in [
            FailedEntry { reads: &[read], ..failure },
            FailedEntry { heads: &[want], ..failure },
            FailedEntry { cause: Cause { group: "changed", ..cause }, ..failure },
        ] {
            assert_eq!(table.put_failed(other), Err(OnceError::UnequalFailure { cell: dep }));
        }
        let failed_shard = ShardOutcomes::new(heap.shared());
        {
            let memo = failed_shard.memo().expect("exclusive shard writer");
            memo.insert(Err(FailedEntry { heads: &[want], ..failure })).expect("local failure");
            assert_eq!(memo.insert(Err(failure)), Err(OnceError::UnequalFailure { cell: dep }));
            assert_eq!(memo.put(Entry { want: dep, ..entry }), Err(OnceError::FrozenAndFailed {
                cell: dep, direction: Conflict::MemoFrozen, cause, needs: None,
            }));
        }
        assert_eq!(failed_shard.commit(&table), Err(OnceError::UnequalFailure { cell: dep }));
        assert_eq!(table.look_failed(dep), Some(failure));
    }

    #[test]
    fn closed_commits_are_ordered_and_independent_of_flights() {
        let heap = blaze_own::testing::heap();
        let (table, _, dep_p, mem_p) = make_closed_table(heap);
        let caller = Want::Fn(make_lib_key(mem_p, 3));
        for tail in [2, 1] {
            let want = Want::Fn(make_lib_key(dep_p, tail));
            assert!(matches!(table.known_or_claim(want, &[caller]), KnownClaim::Freeze(None)));
            let bytes = [tail];
            let out = ContentId::of("test closed", &bytes);
            assert!(table.publish_closed(want, &bytes, out));
            assert!(table.publish_closed(want, &bytes, out));
            assert!(matches!(table.known_or_claim(want, &[caller]), KnownClaim::Bytes(got) if got == bytes));
        }
        let pending = table.pending_puts(heap.alloc());
        assert_eq!(pending.len(), 2);
        assert!(pending[0].0 < pending[1].0);
        assert_eq!(table.next_flight_token.load(Ordering::Relaxed), 0);
    }

    #[test]
    fn recursive_const_probes_and_cache_keys_follow_the_head_owner() {
        let owner = *b"member03";
        let read_tally = Want::Adt(make_lib_key(owner, 1));
        let member = Some((read_tally, false));
        let from_lib = eval_unit(owner, member);
        let from_bin = eval_unit(*b"member04", member);
        assert_eq!(from_lib, owner);
        assert_eq!(from_bin, owner);
        assert_eq!(eval_unit(*b"member05", member), owner);
        assert_eq!(eval_unit(*b"member04", Some((read_tally, true))), owner);
        let builtin = Want::Head(make_lib_key(blaze_scope::BUILTIN_PREFIX, 1));
        assert_eq!(eval_unit(owner, Some((builtin, false))), owner);
    }

    #[test]
    fn named_const_result_carries_only_its_own_bits_length_and_primitive() {
        let heap = blaze_own::testing::heap();
        let frame = Frame::new(blaze_mem::Tag::Infer).expect("constant frame");
        let new_store = || blaze_ladder::front2::tables::head::store_boxed(None, Pointers::NOT_LOOKED_UP, &frame, heap.alloc());
        let mut evaluated = new_store();
        let mut requester = new_store();
        let c = make_lib_key(*b"member03", 1);
        let sibling = make_lib_key(*b"member03", 2);
        evaluated.maps.const_bits.insert(c, 65);
        evaluated.maps.const_tys.insert(c, blaze_typeck::PNode::Char);
        evaluated.maps.const_bits.insert(sibling, 7);
        let answer = ConstAnswer::from_eval(&evaluated, c).expect("named result");
        answer.file(&mut requester, c);
        assert_eq!(requester.maps.const_bits.get(&c), Some(&65));
        assert_eq!(requester.maps.const_tys.get(&c), Some(&blaze_typeck::PNode::Char));
        assert_eq!(requester.maps.const_lens.get(&c), Some(&65));
        assert!(!requester.maps.const_bits.contains_key(&sibling));
        ConstAnswer { bits: u128::MAX, ty: None }.file(&mut requester, sibling);
        assert!(!requester.maps.const_lens.contains_key(&sibling));
    }

    #[test]
    fn once_consts_cache_and_singleflight_deduplicate_and_replay_exact_reads() {
        let heap = blaze_own::testing::heap();
        let (table, core_p, _dep_p, mem_p) = make_closed_table(heap);
        let other_unit = *b"member99";
        let c = make_lib_key(core_p, 77);
        let expected = ConstAnswer { bits: 0x1234, ty: Some(blaze_typeck::PNode::Char) };
        let expected_reads = [
            TableRead::Text { key: c },
            TableRead::Signature { key: c },
        ];

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(43, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 8 << 20).expect("root context");
        let scope = cx.scope();
        scope.narrow_workers(NonZeroU32::new(6).expect("nonzero"), Class::Foreground);

        let eval_count = AtomicU32::new(0);
        let table_ref = &table;
        let eval_ref = &eval_count;
        let reads_ref = &expected_reads;

        const WORKERS: usize = 6;
        let mut handles = Vec::with_capacity_in(WORKERS, cx.frame());
        for _ in 0..WORKERS {
            handles.push(scope.may_overlap("const singleflight worker", 64 << 10, move |_cx: &Cx| {
                let mut waited = false;
                let (bits, replayed) = loop {
                    if let Some((bits, reads)) = table_ref.look_const(mem_p, c) {
                        table_ref.record_const_hit();
                        let mut copy = Vec::with_capacity_in(reads.len(), heap.shared());
                        copy.extend_from_slice(reads);
                        break (bits, copy);
                    }
                    assert!(!waited, "after singleflight wake, cached constant must be present");
                    match table_ref.acquire_const_flight((mem_p, c)) {
                        Ok(guard) => {
                            eval_ref.fetch_add(1, Ordering::Relaxed);
                            table_ref.evaluated_one(c, mem_p);
                            for _ in 0..200 {
                                core::hint::spin_loop();
                            }
                            table_ref.put_const(mem_p, c, expected, reads_ref, true);
                            drop(guard);
                            let mut copy = Vec::with_capacity_in(reads_ref.len(), heap.shared());
                            copy.extend_from_slice(reads_ref);
                            break (expected, copy);
                        }
                        Err(()) => {
                            waited = true;
                        }
                    }
                };
                Ok::<_, Infallible>((bits, replayed))
            }));
        }
        for h in handles.into_iter() {
            let (bits, reads) = h.join(&cx).expect("join const worker");
            assert_eq!(bits, expected);
            assert_eq!(reads.as_slice(), &expected_reads, "cached constant must replay exact TableReads (rule 21)");
        }
        scope.join(&cx).expect("join const scope");

        assert_eq!(eval_count.load(Ordering::Relaxed), 1, "constant must be evaluated exactly once across concurrent workers");
        assert_eq!(table.look_closed_const(c), Some(expected), "closed-dep constant must be cached cross-unit");
        assert!(table.look_const(other_unit, c).is_none(), "member-unit TableReads must never leak across units (rule 21)");
        let counts = table.counts();
        assert_eq!(counts.evaluated, 1);
        assert_eq!(counts.consts, 1);
        assert_eq!(counts.const_hits, u32::try_from(WORKERS - 1).expect("small"));
    }

    #[test]
    fn panic_inside_singleflight_claim_wakes_peers_cleanly() {
        let heap = blaze_own::testing::heap();
        let (table, _core_p, dep_p, mem_p) = make_closed_table(heap);
        let c = make_lib_key(dep_p, 11);
        let expected = ConstAnswer { bits: 99, ty: None };

        let io = bstd::io::Io::simulated(bstd::io::SimWorld::new(47, bstd::io::Limits::USUAL));
        let cx = io.cx(bstd::test::BUDGET, 8 << 20).expect("root context");
        let scope = cx.scope();
        scope.narrow_workers(NonZeroU32::new(4).expect("nonzero"), Class::Foreground);

        let table_ref = &table;
        let const_claimed = AtomicU32::new(0);
        let const_claimed_ref = &const_claimed;
        let c_panic = scope.may_overlap("panicking const claimer", 64 << 10, move |_cx: &Cx| {
            let Ok(Some(guard)) = table_ref.acquire_const_flight((mem_p, c)) else {
                panic!("first caller must acquire const claim");
            };
            const_claimed_ref.store(1, Ordering::Release);
            let res = crate::work::unwinding(|| -> () {
                let _guard = guard;
                for _ in 0..200 {
                    core::hint::spin_loop();
                }
                panic!("simulated panic while evaluating constant");
            });
            assert!(res.is_err(), "panic must be caught by work::unwinding");
            Ok::<_, Infallible>(())
        });
        let c_peer = scope.may_overlap("waiting const peer", 64 << 10, move |_cx: &Cx| {
            while const_claimed_ref.load(Ordering::Acquire) == 0 {
                core::hint::spin_loop();
            }
            match table_ref.acquire_const_flight((mem_p, c)) {
                Err(()) => {
                    // Woke after panic unwind; claim cleanly and populate.
                    let Ok(guard) = table_ref.acquire_const_flight((mem_p, c)) else {
                        panic!("second claim must succeed after panic unwind");
                    };
                    table_ref.put_const(mem_p, c, expected, &[], true);
                    drop(guard);
                }
                Ok(guard) => {
                    table_ref.put_const(mem_p, c, expected, &[], true);
                    drop(guard);
                }
            }
            Ok::<_, Infallible>(())
        });
        c_panic.join(&cx).expect("join panicking const worker");
        c_peer.join(&cx).expect("join waiting const peer");
        scope.join(&cx).expect("join panic recovery scope");

        assert_eq!(table.counts().flight_timeouts, 0, "panic unwind must wake peers immediately without timeout");
        assert_eq!(table.look_closed_const(c), Some(expected));
    }

    /// Rearch Lane R3: `project_head_interface_cell` preserves exact per-symbol `NameCell::Binding`,
    /// structural `NameCell::Module`, and exact `NameCell::Root`/`Files` for foreign crates (and
    /// exact crate metadata for own crates) so moving `pub mod pointer;` -> `pub use blaze_data::pointer;`
    /// in a root crate (`bstd`) invalidates ONLY readers of `pointer` (or `Files`), never unrelated
    /// downstream heads reading `bstd::mem` or `NameCell::Root { bstd }`.
    ///
    /// Includes a Rule 23 planted-bug control showing that coarsening via `project_interface_cell`
    /// collapses both `Binding(bstd_root, "mem")` onto moved `ModExports(bstd_root)` and
    /// `Root(bstd)` onto moved `CrateMeta(bstd)`.
    #[test]
    fn project_head_interface_cell_preserves_per_symbol_foreign_cutoff_and_avoids_crate_meta_cascade() {
        use blaze_drive::cells::Cell;
        use blaze_scope::cell_key::cell_key;
        use blaze_scope::names_cells::{InterfaceCell, NameCell};
        use blaze_surface::Namespace;

        let own_prefix = [0x11u8; 8];
        let bstd_prefix = [0x22u8; 8];
        let own_mod = make_lib_key(own_prefix, 1);
        let bstd_root = make_lib_key(bstd_prefix, 1);

        let foreign_mem = NameCell::Binding { module: bstd_root, name: cell_key(Namespace::Types, "mem") };
        let foreign_pointer = NameCell::Binding { module: bstd_root, name: cell_key(Namespace::Types, "pointer") };
        let foreign_mod = NameCell::Module { module: bstd_root };
        let foreign_root = NameCell::Root { krate: bstd_prefix };
        let foreign_files = NameCell::Files { krate: bstd_prefix };
        let own_binding = NameCell::Binding { module: own_mod, name: cell_key(Namespace::Types, "Local") };
        let own_textual = NameCell::Textual { module: own_mod };
        let own_root = NameCell::Root { krate: own_prefix };
        let own_files = NameCell::Files { krate: own_prefix };

        // 1. Foreign reads stay un-projected (exact per-symbol / structural / crate-meta cells).
        assert_eq!(project_head_interface_cell(own_prefix, foreign_mem), None);
        assert_eq!(project_head_interface_cell(own_prefix, foreign_pointer), None);
        assert_eq!(project_head_interface_cell(own_prefix, foreign_mod), None);
        assert_eq!(project_head_interface_cell(own_prefix, foreign_root), None);
        assert_eq!(project_head_interface_cell(own_prefix, foreign_files), None);

        // 2. Own-crate module reads project to `ModNames`, while own crate-meta stays exact.
        let expected_own_mod = Cell(InterfaceCell::ModNames { module: own_mod }.key());
        assert_eq!(project_head_interface_cell(own_prefix, own_binding), Some(expected_own_mod));
        assert_eq!(project_head_interface_cell(own_prefix, NameCell::Module { module: own_mod }), Some(expected_own_mod));
        assert_eq!(project_head_interface_cell(own_prefix, own_textual), Some(expected_own_mod));
        assert_eq!(project_head_interface_cell(own_prefix, own_root), None);
        assert_eq!(project_head_interface_cell(own_prefix, own_files), None);

        // 3. Simulate `bstd`: `pub mod pointer;` -> `pub use blaze_data::pointer;` (removes `pointer.rs`).
        //    Moved cells on `bstd`: `Binding(bstd_root, pointer)`, `Files(bstd)`, `ModExports(bstd_root)`,
        //    and `CrateMeta(bstd)` (because `CrateMeta` hashes `Files`).
        let moved_on_pointer_reexport = [
            Cell(foreign_pointer.key()),
            Cell(foreign_files.key()),
            Cell(InterfaceCell::ModExports { module: bstd_root }.key()),
            Cell(InterfaceCell::CrateMeta { krate: bstd_prefix }.key()),
        ];
        let place_with_fix = |cell: NameCell| {
            project_head_interface_cell(own_prefix, cell).unwrap_or_else(|| Cell(cell.key()))
        };
        let place_planted_coarse = |cell: NameCell| {
            crate::engine_scope_reads::project_interface_cell(own_prefix, cell).unwrap_or_else(|| Cell(cell.key()))
        };

        // Unrelated downstream head reading `bstd::mem` and `Root(bstd)` hits ZERO moved cells.
        assert!(!moved_on_pointer_reexport.contains(&place_with_fix(foreign_mem)));
        assert!(!moved_on_pointer_reexport.contains(&place_with_fix(foreign_root)));
        assert!(!moved_on_pointer_reexport.contains(&place_with_fix(foreign_mod)));

        // Referencing downstream head reading `bstd::pointer` IS invalidated.
        assert!(moved_on_pointer_reexport.contains(&place_with_fix(foreign_pointer)));

        // Rule 23 planted-bug control: old `project_interface_cell` coarsened BOTH `foreign_mem`
        // and `foreign_root` onto moved cells (`ModExports` and `CrateMeta`), cascading through
        // every unrelated downstream head.
        assert!(
            moved_on_pointer_reexport.contains(&place_planted_coarse(foreign_mem)),
            "PLANTED CONTROL: coarse `project_interface_cell` collapses `Binding(bstd_root, mem)` onto moved `ModExports`"
        );
        assert!(
            moved_on_pointer_reexport.contains(&place_planted_coarse(foreign_root)),
            "PLANTED CONTROL: coarse `project_interface_cell` collapses `Root(bstd)` onto moved `CrateMeta`"
        );
    }
}
