//! The plain store as blaze-keyed's [`Store`]: the handle one process holds.
//!
//! Reads take no shared lock. Every segment this process mapped (the generation it opened on,
//! then what each of its commits and compactions added) is in an insert-only table, each under
//! the index it was mapped at and never removed or replaced: a read probes the segments of the
//! namespaces it asks, in their order, each namespace's newest first, and returns the bytes in
//! place (`map`) or copied into the caller's frame (`read`), with the segment's [`Proof`]. No
//! read checks a byte (decision 18): each segment was proved once, when it was mapped.
//!
//! Puts take no shared lock either (store-next.md, "Puts on every worker"). Each worker puts
//! into its own lane: one [`Held`] batch per namespace written, behind a lock only its worker
//! and the commit take. A put asks the mapped segments (lock-free) and its own lane, nothing
//! else. The one shared step is the commit: under the writer's lock it takes every lane's
//! batches (each lane's lock held for a swap, not for the write), lays them out in key order
//! as one segment per namespace, writes and flips them, and publishes the new segments to the
//! table. A record is visible to its own worker from its put, and to every other reader from
//! its commit's flip; never before.

use core::{
    alloc::Allocator,
    sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering},
};
use std::{alloc::Global, sync::Arc, thread::ThreadId};

use blaze_core::{Driver, Mapping, Native, SharedMap, lock::Lock};
use blaze_int::Int;
use blaze_own::{CachePadded, Erased, Share, cap};
use blaze_keyed::{
    kind::{Key as KeyOf, Kind, Namespace, Tag},
    store::{Compacted, ENTRY, Generation, HEADER, Holder, Put, Read, RootRef, SegmentId, Store, StoreError, TwoValues},
};

use super::{
    core::{Held, MachineNeedles, PutError, machine_in},
    driven::Driven,
    format::{self, Entry, Segment},
    settings::Settings,
    sidecar::{SidecarMapped, SnapshotSidecar},
    verified::Proof,
};
use super::lent::two_values;
use crate::Key;

/// At most this many lanes (worker threads that put) in one process: a cap, not a guess at
/// the machine (128 cores with room for a pool's spares).
pub const LANES_MOST: usize = 4096;

/// One segment this process mapped: its row, its mapping (a clone, kept for the life of the
/// handle: never unmapped while the process runs), its proof, its optional Ribbon/accelerator
/// handle, and whether the segment is still live in the current generation.
struct Mapped {
    seg: Segment,
    map: Mapping,
    proof: Proof,
    sidecar: Option<SnapshotSidecar>,
    live: AtomicBool,
}

impl Mapped {
    fn run(&self) -> &[u8] {
        self.seg.run(self.map.bytes())
    }

    fn probe(&self, sidecars: Option<&SidecarMapped>, key: &Key) -> Option<usize> {
        if self.seg.count == 0 {
            return None;
        }
        let run = self.run();
        match &self.sidecar {
            Some(sidecar) => sidecar.probe_segment(sidecars, run, key).row(),
            None => format::find(run, &key.0),
        }
    }

    fn payload(&self, entry: &Entry) -> Option<&[u8]> {
        let Ok(start) = usize::try_from(entry.at) else { return None };
        let end = start.checked_add(entry.len.widen_to::<usize>())?;
        if start < HEADER || end.widen_to::<u64>() > self.seg.index_at {
            return None;
        }
        self.map.bytes().get(start..end)
    }
}

/// A worker's lane, by index: what [`PlainStore::lane`] made.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct LaneId(usize);

/// One worker's puts not yet committed. `open` takes its puts; `flushing` is what the running
/// commit took from it, kept readable by its worker until the commit's segments are in the
/// table (the global heap: shared with the commit, which borrows its batches).
struct Lane {
    open: Vec<Held>,
    flushing: Option<Arc<Vec<Held>, Global>>,
}

impl Lane {
    fn get(&self, namespace: Namespace, key: &Key) -> Option<(Tag, &[u8])> {
        let flushing = self.flushing.iter().flat_map(|it| it.iter());
        self.open.iter().chain(flushing).filter(|it| it.batch().namespace() == namespace).find_map(|it| it.get(key))
    }

    fn get_any(&self, spaces: &[Namespace], key: &Key) -> Option<(Tag, &[u8])> {
        spaces.iter().find_map(|space| self.get(*space, key))
    }

    fn holds(&self) -> bool {
        self.open.iter().any(|it| !it.batch().is_empty())
    }
}

/// The plain store, as one process holds it: lock-free reads, a lane per worker for puts, one
/// writer for the commit and compaction.
pub struct PlainStore<D: Driver, A: Allocator + Clone> {
    writer: CachePadded<Lock<Driven<D, A>>>,
    /// Index `i` is the `i`th segment mapped; written under the writer's lock, read without it.
    table: SharedMap<usize, Mapped, Global>,
    /// Shared mapped `ribbon` sidecar handle (immutable after open; zero-lock reads).
    sidecars: Option<SidecarMapped>,
    /// How many of `table`'s indexes are in: published with `Release` after their inserts.
    len: CachePadded<AtomicUsize>,
    /// Published after replacement mappings are visible and before any old row is retired.
    table_epoch: CachePadded<AtomicU64>,
    /// The namespaces a read asks, in order.
    reads: Vec<Namespace>,
    /// The namespaces written, in order: each lane holds one batch for each.
    writes: Vec<Namespace>,
    /// What names this machine, as the store was opened with it: a put to a shared namespace
    /// holding one is refused at the put. The commit scans again with the writer's own list,
    /// which [`Driven::machine`] may have grown since.
    needles: MachineNeedles<A>,
    /// The lanes, by index; insert-only, each a lock its worker and the commit take.
    lanes: SharedMap<usize, CachePadded<Lock<Lane>>, Global>,
    /// The next lane's index.
    next_lane: CachePadded<AtomicUsize>,
    /// The lane of each thread that put through [`Store::put`].
    by_thread: SharedMap<ThreadId, usize, Global>,
    /// The generation the table holds, for the proof of a record read from a lane.
    generation: CachePadded<AtomicU64>,
    /// Successful commits published before any flushed batch is let go. A reader or putter
    /// that misses in the table and then in its lane across publication probes again.
    released: CachePadded<AtomicU64>,
}

impl<A: Allocator + Clone> PlainStore<Native, A> {
    /// The plain store in `root/plain`, with the namespaces `settings` name, the writer's
    /// store in `alloc`.
    pub fn open(root: &std::path::Path, settings: &Settings, alloc: A) -> Result<PlainStore<Native, A>, StoreError> {
        Driven::open(root, settings, alloc).and_then(PlainStore::new)
    }
}

// `S`, the store's allocator: `A` names a read's frame in the methods below.
impl<D: Driver, S: Allocator + Clone> PlainStore<D, S> {
    /// The handle over an opened store, made whole first ([`Driven::map_all_for_maintenance`]): a reader of the
    /// handle cannot map, so every row is mapped (and every parked row checked) here.
    pub fn new(mut driven: Driven<D, S>) -> Result<PlainStore<D, S>, StoreError> {
        driven.map_all_for_maintenance()?;
        let mut reads = Vec::with_capacity_in(driven.core().reads().len(), Global);
        reads.extend_from_slice(driven.core().reads());
        let mut writes = Vec::with_capacity_in(driven.core().writes().len(), Global);
        writes.extend_from_slice(driven.core().writes());
        let needles = driven.core().needles().clone();
        let sidecars = driven.core().sidecar_shared_mapped();
        let it = PlainStore {
            writer: CachePadded::new(Lock::new("store.plain.writer", driven)),
            table: SharedMap::new_in("store.plain.table", Global),
            sidecars,
            len: CachePadded::new(AtomicUsize::new(0)),
            table_epoch: CachePadded::new(AtomicU64::new(0)),
            reads,
            writes,
            needles,
            lanes: SharedMap::new_in("store.plain.lanes", Global),
            next_lane: CachePadded::new(AtomicUsize::new(0)),
            by_thread: SharedMap::new_in("store.plain.by_thread", Global),
            generation: CachePadded::new(AtomicU64::new(0)),
            released: CachePadded::new(AtomicU64::new(0)),
        };
        it.refresh(&it.writer.lock())?;
        Ok(it)
    }

    /// The writer back, the handle let go of (a test's simulation, crashed and opened again).
    /// Puts not committed are dropped with their lanes.
    pub fn into_writer(self) -> Driven<D, S> {
        self.writer.into_inner().into_inner()
    }

    /// What the writer mapped since the last refresh, into the table; called under the
    /// writer's lock, so one refresher at a time.
    fn refresh(&self, writer: &Driven<D, S>) -> Result<(), StoreError> {
        let core = writer.core();
        let generation = Generation(core.generation());
        let rows = core.named_rows();
        let owner = Erased::new(Global);
        with (alloc = owner.handle()) {
            let mut live_ids = cap::Vec::with_capacity(rows.len());
            live_ids.extend_from_iter(rows.iter().filter(|it| it.local && !core.is_segment_dropped(it.id)).map(|it| it.digest));
            live_ids.sort_unstable();
            let is_live = |seg: &Segment| live_ids.binary_search(&seg.digest).is_ok();
            let from = self.len.load(Ordering::Relaxed);
            let table = self.table.pin();
            for at in from..core.mapped_count() {
                let proved = core.try_mapped_at(at).ok_or(StoreError::Unfinished { what: "refreshing the mapped segment table" })?;
                let seg = *proved.seg();
                let sidecar = core.sidecar_ref_for(&seg);
                // A prior refresh may have unwound before publishing len. Never
                // retire an entry that find_pass already lent, even on failure.
                let inserted = table.try_insert(
                    at,
                    Mapped {
                        seg,
                        map: proved.mapping().share(),
                        proof: proved.proof(generation),
                        sidecar,
                        live: AtomicBool::new(is_live(&seg)),
                    },
                );
                if let Err(occupied) = inserted {
                    let what = if occupied.current.seg.digest == occupied.not_inserted.seg.digest {
                        "duplicate segment in the insert-only mapping table"
                    } else {
                        "conflicting segment digests in the insert-only mapping table"
                    };
                    return Err(StoreError::Other { what });
                }
            }
            // A replacement may itself be an old, resurrected mapping. Activate all
            // such rows before retiring anything, just as for newly inserted rows.
            let mut retired = cap::Vec::new();
            for at in 0..from {
                if let Some(mapped) = table.get(&at) {
                    let want = is_live(&mapped.seg);
                    if mapped.live.load(Ordering::Relaxed) != want {
                        if want {
                            mapped.live.store(true, Ordering::Release);
                        } else {
                            retired.push(mapped);
                        }
                    }
                }
            }
            self.generation.store(core.generation(), Ordering::Release);
            self.len.store(core.mapped_count(), Ordering::Release);
            if !retired.is_empty() {
                self.table_epoch.fetch_add(1, Ordering::Release);
                for mapped in retired.iter() {
                    mapped.live.store(false, Ordering::Release);
                }
            }
            Ok(())
        }
    }

    /// The segment and entry of `key` in `spaces`, newest first within each namespace; no
    /// lock, no check, Ribbon-accelerated and skipping compacted/retired segments.
    fn find(&self, spaces: &[Namespace], key: &blaze_ids::ContentId) -> Option<(&Mapped, Entry)> {
        let probe_key = Key(*key);
        loop {
            let epoch = self.table_epoch.load(Ordering::Acquire);
            let hit = self.find_pass(spaces, &probe_key);
            // Observing a retirement also observes its epoch. Retry even a hit
            // in case we skipped a moved record in a higher-priority namespace.
            if self.table_epoch.load(Ordering::Acquire) == epoch {
                return hit;
            }
        }
    }

    fn find_pass(&self, spaces: &[Namespace], key: &Key) -> Option<(&Mapped, Entry)> {
        let len = self.len.load(Ordering::Acquire);
        let table = self.table.pin();
        for space in spaces {
            for at in (0..len).rev() {
                let Some(mapped) = table.get(&at) else { continue };
                if !mapped.live.load(Ordering::Acquire) {
                    continue;
                }
                if mapped.seg.namespace != *space {
                    continue;
                }
                if let Some(i) = mapped.probe(self.sidecars.as_ref(), key) {
                    let run = mapped.run();
                    // SAFETY: SharedMap boxes each entry and resizes by copying pointers.
                    // refresh uses only try_insert, so even a duplicate cannot retire the
                    // box. The pin acquired the published entry, which stays allocated for
                    // &self. Its Mapping retains the immutable bytes and live is atomic.
                    let mapped: &Mapped = unsafe { &*core::ptr::from_ref(mapped) };
                    let row = crate::prefix::<ENTRY>(run.get(i.checked_mul(ENTRY)?..)?)?;
                    return Some((mapped, Entry::read(row)));
                }
            }
        }
        None
    }

    /// A new lane, for one worker: its puts touch only it until the commit. A worker that puts
    /// through [`Store::put`] gets one on its first put; a pool that names its workers (a
    /// simulation's) asks for them here.
    pub fn lane(&self) -> Result<LaneId, StoreError> {
        let Ok(id) = self.next_lane.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| {
            (id < LANES_MOST).then(|| id + 1)
        }) else {
            return Err(StoreError::Other { what: "more threads put into one plain store than its lane cap, LANES_MOST" });
        };
        let mut open = Vec::with_capacity_in(self.writes.len(), Global);
        open.extend(self.writes.iter().map(|it| Held::new(*it)));
        let lanes = self.lanes.pin();
        let lane = Lock::new("store.plain.lane", Lane { open, flushing: None });
        if lanes.try_insert(id, CachePadded::new(lane)).is_err() {
            return Err(StoreError::Other { what: "duplicate lane id" });
        }
        Ok(LaneId(id))
    }

    /// The calling thread's lane, made on its first put.
    fn thread_lane(&self) -> Result<LaneId, StoreError> {
        let thread = std::thread::current().id();
        if let Some(&id) = self.by_thread.pin().get(&thread) {
            return Ok(LaneId(id));
        }
        let id = self.lane()?;
        self.by_thread.pin().insert(thread, id.0);
        Ok(id)
    }

    /// The calling thread's lane when it has put anything; a read never makes one.
    fn own_lane(&self) -> Option<LaneId> {
        self.by_thread.pin().get(&std::thread::current().id()).map(|&id| LaneId(id))
    }

    /// `value` under `key` in `namespace`, into `lane`: no shared lock. The same record
    /// committed or held in the lane is [`Put::Same`]; other bytes under the key there are a
    /// [`PutError::Mismatch`]. Another lane holding the key is not looked at: the commit lays
    /// one record for equal bytes, and refuses other bytes as two values.
    pub fn put_in(&self, lane: LaneId, key: Key, namespace: Namespace, tag: Tag, value: &[u8]) -> Result<Put, PutError> {
        if !self.writes.contains(&namespace) {
            return Err(PutError::NotWritable { namespace });
        }
        if namespace != Namespace::LOCAL {
            if let Some((at, needle)) = machine_in(&self.needles, value) {
                return Err(PutError::Machine { key, namespace, at, needle });
            }
        }
        let committed = || -> Option<Result<Put, PutError>> {
            let (mapped, entry) = self.find(core::slice::from_ref(&namespace), &key.0)?;
            let Some(kept) = mapped.payload(&entry) else {
                return Some(Err(PutError::NotWritable { namespace }));
            };
            if entry.tag == tag && kept == value {
                return Some(Ok(Put::Same));
            }
            Some(Err(PutError::Mismatch(two_values(&key, Holder::Committed, entry.tag, kept, tag, value))))
        };
        let released = self.released.load(Ordering::Acquire);
        if let Some(answer) = committed() {
            return answer;
        }
        let lanes = self.lanes.pin();
        let mut state = lanes.get(&lane.0).ok_or(PutError::NotWritable { namespace })?.lock();
        if let Some((kept_tag, kept)) = state.flushing.iter().flat_map(|it| it.iter()).filter(|it| it.batch().namespace() == namespace).find_map(|it| it.get(&key)) {
            if kept_tag == tag && kept == value {
                return Ok(Put::Same);
            }
            return Err(PutError::Mismatch(two_values(&key, Holder::ThisProcess, kept_tag, kept, tag, value)));
        }
        if self.released.load(Ordering::Acquire) != released {
            if let Some(answer) = committed() {
                return answer;
            }
        }
        // A failed commit must be able to restore both batches in one offset space.
        let flushing = state.flushing.iter().flat_map(|it| it.iter())
            .find(|it| it.batch().namespace() == namespace).map_or(0, |it| it.batch().bytes());
        let held = state.open.iter_mut().find(|it| it.batch().namespace() == namespace)
            .ok_or(PutError::NotWritable { namespace })?;
        let end = flushing.saturating_add(held.batch().bytes()).saturating_add(value.len().widen_to::<u64>());
        if (end > format::OFFSET_MOST || format::aligned(end) > (usize::MAX >> 1).widen_to::<u64>())
            && held.get(&key).is_none()
        {
            return Err(PutError::TooLong { key, len: value.len().widen_to::<u64>() });
        }
        held.put(key, tag, value)
    }

    /// The record under `key` in `lane`'s puts not yet committed, in `self.reads`' order,
    /// copied into `frame`; the frame back on a miss.
    fn lane_copy<A: Allocator>(&self, lane: LaneId, key: &Key, frame: A) -> Result<(Tag, Vec<u8, A>), A> {
        let lanes = self.lanes.pin();
        let Some(registered) = lanes.get(&lane.0) else { return Err(frame) };
        let state = registered.lock();
        match state.get_any(&self.reads, key) {
            Some((tag, bytes)) => {
                let mut out = Vec::with_capacity_in(bytes.len(), frame);
                out.extend_from_slice(bytes);
                Ok((tag, out))
            }
            None => Err(frame),
        }
    }

    /// What a read from `lane` sees (`None`: a reader that put nothing): the committed record
    /// under `key`, else the lane's own. The lane is asked after the table, and the table
    /// again when a commit let go of its flushed batches between the two: their records are
    /// in the table by then, as the commit publishes the table before it lets go.
    pub fn get<A: Allocator>(&self, lane: Option<LaneId>, key: &Key, frame: A) -> Option<(Tag, Vec<u8, A>, Proof)> {
        let released = self.released.load(Ordering::Acquire);
        if let Some((mapped, entry)) = self.find(&self.reads, &key.0) {
            return copied(mapped, &entry, frame);
        }
        let frame = match self.lane_copy(lane?, key, frame) {
            Ok((tag, bytes)) => return Some((tag, bytes, own_proof(self.generation.load(Ordering::Acquire)))),
            Err(frame) => frame,
        };
        if self.released.load(Ordering::Acquire) != released {
            if let Some((mapped, entry)) = self.find(&self.reads, &key.0) {
                return copied(mapped, &entry, frame);
            }
        }
        None
    }

    /// Every lane's batches committed at once (the one shared step): see the module's docs.
    pub fn commit_lanes(&self) -> Result<Generation, StoreError> {
        let mut writer = self.writer.lock();
        // Each lane's batches, moved out for this commit and kept readable by its worker; a
        // lane's lock is held for the swap only, so its worker puts on into a fresh batch.
        let lanes = self.lanes.pin();
        let owner = Erased::new(Global);
        with (alloc = owner.handle()) {
            let mut ordered = cap::Vec::new();
            ordered.extend_from_iter(lanes.iter());
            ordered.sort_unstable_by_key(|&(id, _)| *id);
            if ordered.iter().any(|(_, lane)| lane.lock().flushing.is_some()) {
                return Err(StoreError::Busy { phase: "finishing a previous lane commit" });
            }
            let mut taken = cap::Vec::new();
            for &(_, lane) in ordered.iter() {
                let mut state = lane.lock();
                if !state.holds() {
                    continue;
                }
                let mut fresh = Vec::with_capacity_in(self.writes.len(), Global);
                fresh.extend(self.writes.iter().map(|it| Held::new(*it)));
                let open = core::mem::replace(&mut state.open, fresh);
                let flushing = Arc::new_in(open, Global);
                state.flushing = Some(Arc::clone(&flushing));
                taken.push((lane, flushing));
            }
            let outcome = {
                let mut batches = cap::Vec::new();
                for (_, held) in taken.iter() {
                    batches.extend_from_iter(held.iter().map(|it| it.batch()).filter(|it| !it.is_empty()));
                }
                writer.commit_with(&batches)
            };
            let publication = if outcome.is_ok() {
                // Publish both the table and the retry signal before any lane can miss its batch.
                self.refresh(&writer).map(|()| {
                    self.released.fetch_add(1, Ordering::Release);
                })
            } else {
                Ok(())
            };
            let mut restore = Ok(());
            taken.reverse();
            while let Some((lane, flushing)) = taken.pop() {
                let mut state = lane.lock();
                state.flushing = None;
                if outcome.is_err() || publication.is_err() {
                    // Given back, ahead of the puts made while the commit ran.
                    match Arc::try_unwrap(flushing) {
                        Ok(mut back) => {
                            for (back, since) in back.iter_mut().zip(state.open.iter()) {
                                back.absorb(since);
                            }
                            state.open = back;
                        }
                        Err(shared) => {
                            state.flushing = Some(shared);
                            restore = Err(StoreError::Other { what: "a failed commit still has a shared lane batch" });
                        }
                    }
                }
            }
            restore?;
            publication?;
            outcome.map(|it| Generation(it.generation))
        }
    }

    /// The writer, for what the trait does not cover (pull, publish, scrub).
    pub fn writer(&self) -> blaze_core::lock::LockGuard<'_, Driven<D, S>> {
        self.writer.lock()
    }
}

/// A record put and not yet committed has no segment: its proof is this process's own segment
/// to be, which a segment this process wrote is trusted as (decision 18).
fn own_proof(generation: u64) -> Proof {
    Proof::own(Generation(generation))
}

/// A read of kind `asked` at `key`, which holds `held_len` bytes of kind `held_tag` (rule 21):
/// no value of the read's to compare, so no length and no differing byte.
fn read_of_another_kind(key: blaze_ids::ContentId, asked: Tag, held: Holder, held_tag: Tag, held_len: usize) -> TwoValues {
    TwoValues { key, tag: asked, len: None, held_tag, held_len: held_len.widen_to::<u64>(), held, differs_at: None }
}

/// `entry`'s payload in `mapped`, copied into `frame`, with its tag and proof.
fn copied<A: Allocator>(mapped: &Mapped, entry: &Entry, frame: A) -> Option<(Tag, Vec<u8, A>, Proof)> {
    let payload = mapped.payload(entry)?;
    let mut bytes = Vec::with_capacity_in(payload.len(), frame);
    bytes.extend_from_slice(payload);
    Some((entry.tag, bytes, mapped.proof))
}

// `S`, the store's allocator: `A` is the trait's, a read's frame.
impl<D: Driver, S: Allocator + Clone> Store for PlainStore<D, S> {
    type Held<A: Allocator> = Vec<u8, A>;
    type Verified = Proof;

    /// Copied from its mapped segment into `frame` (the segment is mapped already, so this is
    /// the page cache's bytes with no system call; `Driven::get_into` is the `pread` path for a
    /// caller with no mapping), else from the calling thread's own lane.
    fn read<K: Kind, A: Allocator>(&self, key: &KeyOf<K>, frame: A) -> Result<Option<Read<Proof, Vec<u8, A>>>, StoreError> {
        match self.get(self.own_lane(),&Key(key.id()), frame) {
            None => Ok(None),
            Some((tag, bytes, from)) if tag != K::TAG => {
                let held = if from.is_own() { Holder::ThisProcess } else { Holder::Committed };
                Err(StoreError::TwoValues(read_of_another_kind(key.id(), K::TAG, held, tag, bytes.len())))
            }
            Some((_, bytes, from)) => Ok(Some(Read { bytes, from })),
        }
    }

    /// In place in its mapped segment. A record put and not yet committed is in no segment, so
    /// it is not mapped: [`StoreError::Uncommitted`] names it, never a quiet `None`.
    fn map<K: Kind>(&self, key: &KeyOf<K>) -> Result<Option<Read<Proof, &[u8]>>, StoreError> {
        let released = self.released.load(Ordering::Acquire);
        let mut found = self.find(&self.reads, &key.id());
        if found.is_none() {
            if let Some(lane) = self.own_lane() {
                let lanes = self.lanes.pin();
                let registered = lanes.get(&lane.0).ok_or(StoreError::Other { what: "calling thread lost its registered lane" })?;
                if registered.lock().get_any(&self.reads, &Key(key.id())).is_some() {
                    return Err(StoreError::Uncommitted { tag: K::TAG, key: key.id() });
                }
            }
            if self.released.load(Ordering::Acquire) != released {
                found = self.find(&self.reads, &key.id());
            }
        }
        let Some((mapped, entry)) = found else { return Ok(None) };
        if entry.tag != K::TAG {
            return Err(StoreError::TwoValues(read_of_another_kind(key.id(), K::TAG, Holder::Committed, entry.tag, entry.len.widen_to::<usize>())));
        }
        let bytes = mapped.payload(&entry).ok_or(StoreError::Layout {
            segment: SegmentId(mapped.seg.digest), what: "record outside its payload area", at: entry.at,
        })?;
        Ok(Some(Read { bytes, from: mapped.proof }))
    }

    /// Into the calling thread's lane: no shared lock ([`PlainStore::put_in`]).
    fn put<K: Kind>(&self, key: &KeyOf<K>, namespace: Namespace, bytes: &[u8]) -> Result<Put, StoreError> {
        let lane = self.thread_lane()?;
        match self.put_in(lane, Key(key.id()), namespace, K::TAG, bytes) {
            Ok(put) => Ok(put),
            // Other bytes under the key: an answer, not a failure.
            Err(PutError::Mismatch(_)) => Ok(Put::Other),
            Err(refused) => Err(refused.into_store(K::TAG)),
        }
    }

    fn commit(&self) -> Result<Generation, StoreError> {
        self.commit_lanes()
    }

    /// Roots `roots`' records under the root `compact` (each record kept, with its key: the
    /// store cannot read what a record of another kind names, so what a root's record names is
    /// the caller's to root too), sets the cap, commits, then compacts in bounded slices on the
    /// calling thread as it is (the caller runs it beside builds, on a thread it lowered).
    fn compact(&self, roots: &[RootRef], cap: u64) -> Result<Compacted, StoreError> {
        // The lanes' puts first, so the compaction's commit holds only its root.
        self.commit_lanes()?;
        let mut writer = self.writer.lock();
        let owner = Erased::new(Global);
        with (alloc = owner.handle()) {
            let mut keys = cap::Vec::with_capacity(roots.len());
            keys.extend_from_iter(roots.iter().map(|it| Key(it.key)));
            writer.root("compact", &keys)?;
        }
        writer.core_mut().set_cap(cap);
        writer.commit_with(&[])?;
        // Each slice replaces at least one segment, so one a segment (and one to say there is
        // no more) bounds them.
        let most = u32::try_from(writer.core().segments().len()).unwrap_or(u32::MAX).saturating_add(1);
        let slices = writer.compact_foreground(most)?;
        self.refresh(&writer)?;
        let mut out = Compacted::default();
        for it in &slices {
            out.kept = out.kept.saturating_add(it.kept);
            out.freed = out.freed.saturating_add(it.dropped);
            out.kept_bytes = out.kept_bytes.saturating_add(it.bytes_out);
            out.freed_bytes = out.freed_bytes.saturating_add(it.bytes_in.saturating_sub(it.bytes_out));
        }
        Ok(out)
    }
}

#[cfg(test)]
mod tests {
    use std::{path::Path, sync::mpsc, thread};

    use blaze_core::{FileName, sim::{Faults, Sim}};
    use blaze_ids::ContentId;
    use blaze_keyed::kind::Certificate;

    use super::{Driven, Global, Key, KeyOf, Kind, Namespace, Ordering, PlainStore, Put, PutError, Store, StoreError};
    use crate::{must_ok, must_some};
    use crate::plain::{Liveness, LockStep, PlainConfig};

    fn store() -> PlainStore<Sim, Global> {
        let cfg = PlainConfig {
            dir: must_some(FileName::new("plain"), "store directory"),
            tags: 0,
            cap_bytes: u64::MAX,
            boot: 1,
            nonce: 17,
            durable: true,
            machine: PlainConfig::empty_machine(Global),
            writes: vec![Namespace::LOCAL],
            reads: vec![Namespace::LOCAL],
            liveness: Liveness::Everything,
            lock_step: LockStep::Backoff,
        };
        let sim = Sim::new(17, Faults::default());
        let writer = must_ok(Driven::with(sim, Path::new("/sim"), cfg, Global), "open");
        must_ok(PlainStore::new(writer), "map")
    }

    #[test]
    fn a_refresh_cannot_make_a_previously_retired_record_visible() {
        let store = store();
        let lane = must_ok(store.lane(), "lane");
        let key = Key(ContentId::of("retired", b"old"));
        must_ok(store.put_in(lane, key, Namespace::LOCAL, Certificate::TAG, b"old"), "put");
        must_ok(store.commit_lanes(), "commit");
        let (mapped, _) = must_some(store.find(&store.reads, &key.0), "live");
        mapped.live.store(false, Ordering::Release);
        // A later refresh has published replacements for unrelated records.
        store.table_epoch.fetch_add(1, Ordering::Release);
        assert!(store.get(None, &key, Global).is_none());
        assert_eq!(must_ok(store.put_in(lane, key, Namespace::LOCAL, Certificate::TAG, b"old"), "put again"), Put::Written);
    }

    #[test]
    fn repeated_lane_exhaustion_does_not_reuse_insert_only_slots() {
        let store = store();
        store.next_lane.store(usize::MAX, Ordering::Relaxed);
        assert!(store.lane().is_err());
        assert!(store.lane().is_err());
    }

    #[test]
    fn readers_keep_their_own_records_through_lane_release() {
        let store = &store();
        for round in 0..16u8 {
            thread::scope(|scope| {
                let (ready, workers) = mpsc::channel();
                for worker in 0..2u8 {
                    let ready = ready.clone();
                    scope.spawn(move || {
                        let value = [worker, round];
                        let key = KeyOf::<Certificate>::from_id(ContentId::of("lane read", &value));
                        assert_eq!(must_ok(store.put(&key, Namespace::LOCAL, &value), "put"), Put::Written);
                        let lane = must_some(store.own_lane(), "put created a lane");
                        let (published, done) = mpsc::channel();
                        must_ok(ready.send(published), "committer waiting");
                        drop(ready);
                        loop {
                            let finished = match done.try_recv() {
                                Ok(()) => true,
                                Err(mpsc::TryRecvError::Empty) => false,
                                Err(mpsc::TryRecvError::Disconnected) => panic!("committer stopped before publication"),
                            };
                            let (_, bytes, _) = must_some(store.get(Some(lane), &Key(key.id()), Global), "own get");
                            assert_eq!(bytes.as_slice(), &value);
                            let read = must_some(must_ok(store.read(&key, Global), "read"), "own read");
                            assert_eq!(read.bytes.as_slice(), &value);
                            match store.map(&key) {
                                Ok(Some(mapped)) => assert_eq!(mapped.bytes, &value),
                                Ok(None) => panic!("worker {worker} lost its record in round {round}"),
                                Err(StoreError::Uncommitted { .. }) if !finished => {}
                                Err(why) => panic!("worker {worker} could not map its record in round {round}: {why:?}"),
                            }
                            if finished {
                                break;
                            }
                        }
                    });
                }
                drop(ready);
                let mut waiting = workers.into_iter();
                let workers = [must_some(waiting.next(), "first worker"), must_some(waiting.next(), "second worker")];
                assert!(waiting.next().is_none());
                must_ok(store.commit_lanes(), "commit both lanes");
                for published in workers {
                    must_ok(published.send(()), "reader waiting");
                }
            });
        }
    }

    #[test]
    fn conflicting_put_during_release_cannot_poison_the_next_commit() {
        let store = store();
        let lane = must_ok(store.lane(), "lane");
        for round in 0..32u8 {
            let key = Key(ContentId::of("lane conflict", &[round]));
            let put = |value: &[u8]| store.put_in(lane, key, Namespace::LOCAL, Certificate::TAG, value);
            assert_eq!(must_ok(put(b"first"), "put"), Put::Written);
            thread::scope(|scope| {
                let commit = scope.spawn(|| store.commit_lanes());
                loop {
                    match put(b"other") {
                        Err(PutError::Mismatch(_)) => {}
                        Err(why) => panic!("unexpected refusal in round {round}: {why:?}"),
                        Ok(outcome) => panic!("conflicting put accepted in round {round}: {outcome:?}"),
                    }
                    assert_eq!(must_ok(put(b"first"), "repeat put"), Put::Same);
                    if commit.is_finished() {
                        break;
                    }
                }
                must_ok(must_ok(commit.join(), "committer"), "first commit");
            });
            must_ok(store.commit_lanes(), "no conflicting record left in the lane");
            assert_eq!(must_some(store.get(None, &key, Global), "committed").1, b"first");
        }
    }
}
