//! A sink that keeps every span and event as plain data, its times from a clock passed in and
//! its memory from an allocator passed in: a test's oracle and a simulation's trace. Each thread
//! appends lock-free to its own private chunked span buffer (zero cross-core spin contention),
//! and [`Capture::records`] merges all per-thread buffers on demand.
//!
//! Nothing is ambient: the clock is a [`Clock`] value and the allocator an `A` the caller names
//! (a test hands `blaze_own::testing::heap().shared()`, a simulation its frame's handle).

use core::{
    alloc::Allocator,
    cell::{RefCell, UnsafeCell},
    fmt::{self, Write as _},
    mem::MaybeUninit,
    ptr,
    sync::atomic::{AtomicPtr, AtomicU64, AtomicUsize, Ordering},
};

use blaze_own::{
    Alloc, Box, DropWith, Erased, Int as _, LinearGuard, String, Vec, blaze_int::idx, cap::Vec as CapVec,
};

use crate::{
    Attributes, Event, Id, Level, Metadata, Parent, Record, Sink,
    field::{Field, Visit},
};

/// Where a capture's ticks come from.
pub trait Clock: Sync {
    fn ticks(&self) -> u64;
}

/// A clock that counts from 1, saturating at the last representable tick. Deterministic, so two
/// runs of one test capture equal records.
pub struct Counter(AtomicU64);

impl Counter {
    pub const fn new() -> Counter {
        Counter(AtomicU64::new(0))
    }
}

impl Default for Counter {
    fn default() -> Counter {
        Counter::new()
    }
}

impl Clock for Counter {
    fn ticks(&self) -> u64 {
        match self.0.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |tick| tick.checked_add(1)) {
            Ok(previous) => previous + 1,
            Err(last) => last,
        }
    }
}

/// A field's value as kept: a number as itself, anything else as its text (`Display` for `%`
/// and a message, `Debug` for `?`), in the capture's allocator.
#[derive(Clone, Debug, PartialEq)]
pub enum Kept<A: Allocator> {
    I64(i64),
    U64(u64),
    F64(f64),
    Bool(bool),
    I128(i128),
    U128(u128),
    Text(String<A>),
}

impl<A: Allocator> Kept<A> {
    /// Its text, when it is text.
    pub fn text(&self) -> Option<&str> {
        match self {
            Kept::Text(text) => Some(text.as_str()),
            Kept::I64(_) | Kept::U64(_) | Kept::F64(_) | Kept::Bool(_) | Kept::I128(_) | Kept::U128(_) => None,
        }
    }

    /// Deep-copies this field value into `alloc`.
    fn clone_in(&self, alloc: A) -> Kept<A>
    where
        A: Copy,
    {
        match self {
            Kept::I64(v) => Kept::I64(*v),
            Kept::U64(v) => Kept::U64(*v),
            Kept::F64(v) => Kept::F64(*v),
            Kept::Bool(v) => Kept::Bool(*v),
            Kept::I128(v) => Kept::I128(*v),
            Kept::U128(v) => Kept::U128(*v),
            Kept::Text(text) => Kept::Text(String::from_str_in(text.as_str(), alloc)),
        }
    }
}

/// One span or event kept.
#[derive(Clone, Debug, PartialEq)]
pub struct Captured<A: Allocator> {
    /// From 1, in the order they began: a span's [`Id`].
    pub id: u64,
    pub name: &'static str,
    pub target: &'static str,
    pub level: Level,
    pub event: bool,
    /// The span it is inside; `None` at the root.
    pub parent: Option<u64>,
    /// Each field given, in the order given; a later `record` of one replaces it in place.
    /// Returned records own their fields and can outlive the capture.
    pub fields: Vec<(&'static str, Kept<A>), A>,
    pub start: u64,
    /// Last handle drop, clamped to the start if the clock regresses. An event ends
    /// at its start. Open spans have no end.
    pub end: Option<u64>,
    /// How many times it was entered.
    pub entered: u32,
}

impl<A: Allocator> Captured<A> {
    /// The value of its field `name`.
    pub fn field(&self, name: &str) -> Option<&Kept<A>> {
        self.fields.iter().find(|it| it.0 == name).map(|it| &it.1)
    }

    /// Deep-copies this captured record into `alloc`.
    fn clone_in(&self, alloc: A) -> Captured<A>
    where
        A: Copy,
    {
        let mut fields = Vec::with_capacity_in(self.fields.len(), alloc);
        for (name, value) in self.fields.iter() {
            fields.push((*name, value.clone_in(alloc)));
        }
        Captured {
            id: self.id,
            name: self.name,
            target: self.target,
            level: self.level,
            event: self.event,
            parent: self.parent,
            fields,
            start: self.start,
            end: self.end,
            entered: self.entered,
        }
    }
}

/// Operations logged per thread in fixed-capacity append-only [`Chunk`]s and folded once by
/// [`Capture::records`].
enum Op<A: Allocator> {
    Create(Captured<A>),
    Enter { id: u64 },
    Record { id: u64, order: u64, fields: Vec<(&'static str, Kept<A>), A> },
    Close { id: u64, tick: u64 },
}

/// Ops stored inline per append-only log chunk; chunks are never moved or reallocated once linked,
/// so [`Capture::records`] can read published prefixes lock-free even while threads append.
const CHUNK_CAP: usize = 64;

struct Chunk<A: Allocator> {
    /// Number of initialized entries in `ops[0..len]`, published with `Release` by the owning
    /// thread after writing `ops[len]` and read with `Acquire` by [`Capture::records`].
    len: AtomicUsize,
    /// Next chunk in this thread's append-only chain (`Release` on link, `Acquire` on read).
    next: AtomicPtr<Chunk<A>>,
    ops: [UnsafeCell<MaybeUninit<Op<A>>>; CHUNK_CAP],
}

impl<A: Allocator> Chunk<A> {
    fn new() -> Chunk<A> {
        Chunk {
            len: AtomicUsize::new(0),
            next: AtomicPtr::new(ptr::null_mut()),
            ops: [const { UnsafeCell::new(MaybeUninit::uninit()) }; CHUNK_CAP],
        }
    }
}

impl<A: Allocator> Drop for Chunk<A> {
    fn drop(&mut self) {
        let len = *self.len.get_mut();
        for slot in self.ops.iter_mut().take(len) {
            // SAFETY: `ops[0..len]` were initialized before `len` was published, and `&mut self`
            // guarantees exclusive teardown in `Capture::drop`.
            unsafe { slot.get_mut().assume_init_drop() };
        }
    }
}

/// Per-thread lock-free buffer owned exclusively by thread `tid` for writes and readable lock-free
/// by [`Capture::records`] through its immutable chunk prefix chain.
struct Lane<A: Allocator> {
    tid: u64,
    next_lane: AtomicPtr<Lane<A>>,
    head: AtomicPtr<Chunk<A>>,
    /// Snapshot readers stop at the observed tail, even if the writer keeps appending.
    tail: AtomicPtr<Chunk<A>>,
    /// Calling thread's active entered-span stack, touched strictly by the owning thread `tid`.
    /// Own its allocator so even an unpublished lane can drop independently.
    entered: RefCell<Vec<u64, A>>,
}

impl<A: Allocator + Copy> Lane<A> {
    fn new(tid: u64, alloc: A) -> Lane<A> {
        Lane {
            tid,
            next_lane: AtomicPtr::new(ptr::null_mut()),
            head: AtomicPtr::new(ptr::null_mut()),
            tail: AtomicPtr::new(ptr::null_mut()),
            entered: RefCell::new(Vec::new_in(alloc)),
        }
    }
}

/// Only `Capture::lane` wraps the calling thread's lane. The shared reference to a
/// lane containing a RefCell makes this writer neither Send nor Sync. Readers
/// traversing the list only obtain a bare lane, never its writer.
struct LocalLane<'a, A: Allocator>(&'a Lane<A>);

impl<A: Allocator + Copy> LocalLane<'_, A> {
    /// Appends `op` to this thread's private chunk chain with zero locks and zero cross-core
    /// atomic contention.
    #[inline]
    fn push(&self, op: Op<A>, alloc: A) {
        let mut spare: Option<Box<Chunk<A>, A>> = None;
        loop {
            let cur = self.0.tail.load(Ordering::Relaxed);
            // SAFETY: a non-null tail is live until teardown and only this thread writes it.
            let chunk = unsafe { cur.as_ref() };
            if let Some(chunk) = chunk {
                let len = chunk.len.load(Ordering::Relaxed);
                if let Some(slot) = chunk.ops.get(len) {
                    // SAFETY: the local writer alone owns the unpublished slot at len.
                    // No callbacks run between reading len and publishing the new prefix.
                    unsafe { (*slot.get()).write(op) };
                    chunk.len.store(len + 1, Ordering::Release);
                    return;
                }
            }
            if let Some(mut next) = spare {
                let [first, ..] = &mut next.ops;
                first.get_mut().write(op);
                *next.len.get_mut() = 1;
                let (next_ptr, _) = Box::into_raw_with_allocator(next);
                let link = match chunk {
                    Some(chunk) => &chunk.next,
                    None => &self.0.head,
                };
                link.store(next_ptr, Ordering::Release);
                self.0.tail.store(next_ptr, Ordering::Release);
                return;
            }
            // Allocation may itself trace and move the tail. Re-read it before linking.
            spare = Some(Box::new_in(Chunk::new(), alloc));
        }
    }

    /// Current innermost entered span on this thread.
    #[inline]
    fn current_entered(&self) -> Option<u64> {
        self.0.entered.borrow().last().copied()
    }

    /// Pushes `span_id` onto this thread's entered-span stack.
    #[inline]
    fn push_entered(&self, span_id: u64) {
        let mut stack = self.0.entered.borrow_mut();
        while stack.len() == stack.capacity() {
            let limit = (usize::MAX >> 1) / size_of::<u64>();
            let capacity = stack.len().max(4).saturating_mul(2).min(limit);
            if capacity <= stack.len() {
                crate::record::PROFILE.unrecorded.fetch_add(1, Ordering::Relaxed);
                return;
            }
            let alloc = *stack.allocator();
            drop(stack);
            // Allocator callbacks can inspect or grow the same stack.
            let mut larger = Vec::with_capacity_in(capacity, alloc);
            stack = self.0.entered.borrow_mut();
            if stack.capacity() < capacity {
                larger.extend_from_slice(stack.as_slice());
                core::mem::swap(&mut *stack, &mut larger);
            }
            drop(stack);
            drop(larger);
            stack = self.0.entered.borrow_mut();
        }
        stack.push(span_id);
    }

    /// Removes the innermost matching `span_id` from this thread's entered-span stack.
    #[inline]
    fn pop_entered(&self, span_id: u64) {
        let mut stack = self.0.entered.borrow_mut();
        if let Some(at) = stack.iter().rposition(|it| *it == span_id) {
            stack.remove_shift(at);
        }
    }
}

#[inline]
fn thread_id() -> Option<u64> {
    let tid = crate::record::THREAD.capture_tid.get();
    if tid != 0 {
        return Some(tid);
    }
    let fresh = fresh_id(&crate::record::PROFILE.next_thread_id)?;
    crate::record::THREAD.capture_tid.set(fresh);
    Some(fresh)
}

// Reusing an id could make a TLS cache hit point to a freed lane or another thread's stack.
fn fresh_id(counter: &AtomicU64) -> Option<u64> {
    match counter.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1)) {
        Ok(id) => Some(id),
        Err(_) => {
            crate::record::PROFILE.unrecorded.fetch_add(1, Ordering::Relaxed);
            None
        }
    }
}

/// The sink: [`crate::with_thread_sink`] it for the code under test, then read
/// [`Capture::records`].
pub struct Capture<C: Clock, A: Allocator + Copy> {
    clock: C,
    most: Level,
    alloc: A,
    capture_id: AtomicU64,
    next_id: AtomicU64,
    next_update: AtomicU64,
    /// Page k covers ids [2^k, 2^(k+1)). A published page never moves. Unused and
    /// closed ids have zero handles, so duplicate closes cannot decrement another span.
    /// Each non-null pointer owns a boxed slice of exactly 2^k counters.
    handles: [AtomicPtr<AtomicUsize>; idx(usize::BITS)],
    lanes: AtomicPtr<Lane<A>>,
}

impl<C: Clock, A: Allocator + Copy> Drop for Capture<C, A> {
    fn drop(&mut self) {
        for (k, page) in self.handles.iter_mut().enumerate() {
            let raw = *page.get_mut();
            if !raw.is_null() {
                let counts = ptr::slice_from_raw_parts_mut(raw, 1usize << k);
                // SAFETY: handle_count published exactly 2^k counters in slot k.
                // Exclusive teardown restores the original slice and its allocator once.
                drop(unsafe { Box::from_raw_in(counts, self.alloc) });
            }
        }
        let mut lane_ptr = *self.lanes.get_mut();
        while !lane_ptr.is_null() {
            // SAFETY: `lane_ptr` was allocated with `Box::new_in(..., self.alloc)` in `lane_slow`
            // and `&mut self` guarantees exclusive teardown with no concurrent readers or writers.
            let mut lane = unsafe { Box::from_raw_in(lane_ptr, self.alloc) };
            lane_ptr = *lane.next_lane.get_mut();
            let mut chunk_ptr = *lane.head.get_mut();
            while !chunk_ptr.is_null() {
                // SAFETY: each chunk was boxed with self.alloc and linked exactly once.
                // Exclusive teardown reclaims it after the last reader or writer.
                let mut chunk = unsafe { Box::from_raw_in(chunk_ptr, self.alloc) };
                chunk_ptr = *chunk.next.get_mut();
                drop(chunk);
            }
        }
    }
}

impl<C: Clock, A: Allocator + Copy> Capture<C, A> {
    /// Keeps every site compiled in, in `alloc`.
    pub const fn new(clock: C, alloc: A) -> Capture<C, A> {
        Capture::at(clock, Level::TRACE, alloc)
    }

    /// Keeps the sites at `most` or less verbose, in `alloc`.
    pub const fn at(clock: C, most: Level, alloc: A) -> Capture<C, A> {
        Capture {
            clock,
            most,
            alloc,
            capture_id: AtomicU64::new(0),
            next_id: AtomicU64::new(1),
            next_update: AtomicU64::new(1),
            handles: [const { AtomicPtr::new(ptr::null_mut()) }; idx(usize::BITS)],
            lanes: AtomicPtr::new(ptr::null_mut()),
        }
    }

    /// Only the creator may allocate a page. Forged or stale ids never cause allocation.
    fn handle_count(&self, id: u64, create: bool) -> Option<&AtomicUsize> {
        let Ok(id) = usize::try_from(id) else { return None };
        if id == 0 {
            return None;
        }
        let page = id.ilog2();
        let base = 1usize << page;
        let slot = self.handles.get(idx(page))?;
        let mut raw = slot.load(Ordering::Acquire);
        if raw.is_null() && create {
            let mut counts = Vec::with_capacity_in(base, self.alloc);
            counts.resize_with(base, || AtomicUsize::new(0));
            let (page, alloc) = Box::into_raw_with_allocator(counts.into_boxed_slice());
            let new = page.cast::<AtomicUsize>();
            raw = match slot.compare_exchange(ptr::null_mut(), new, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => new,
                Err(winner) => {
                    // SAFETY: the failed CAS never published our allocation.
                    drop(unsafe { Box::from_raw_in(page, alloc) });
                    winner
                }
            };
        }
        if raw.is_null() {
            return None;
        }
        // SAFETY: the winning CAS published a fully initialized slice of length base.
        // Acquire observes it and Capture owns it until exclusive teardown.
        unsafe { core::slice::from_raw_parts(raw, base) }.get(id - base)
    }

    #[inline]
    fn id(&self) -> Option<u64> {
        let cid = self.capture_id.load(Ordering::Relaxed);
        if cid != 0 {
            return Some(cid);
        }
        let fresh = fresh_id(&crate::record::PROFILE.next_capture_id)?;
        match self.capture_id.compare_exchange(0, fresh, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(_) => Some(fresh),
            Err(existing) => Some(existing),
        }
    }

    /// Returns this calling thread's private [`Lane`], creating and lock-free linking it once on
    /// first use. Hot path compares the capture id against a thread-local cached pointer.
    #[inline]
    fn lane(&self) -> Option<LocalLane<'_, A>> {
        let cid = self.id()?;
        let (cached_cid, cached_ptr) = crate::record::THREAD.capture_lane.get();
        if cached_cid == cid && !cached_ptr.is_null() {
            // SAFETY: `cid` uniquely identifies this live `&self` `Capture` (ids are never reused),
            // and this thread cached its own boxed Lane<A>, live until Capture::drop.
            return Some(LocalLane(unsafe { &*cached_ptr.cast::<Lane<A>>() }));
        }
        Some(LocalLane(self.lane_slow(cid, thread_id()?)))
    }

    #[cold]
    fn lane_slow(&self, cid: u64, tid: u64) -> &Lane<A> {
        let mut scanned = ptr::null_mut();
        let mut node: Option<Box<Lane<A>, A>> = None;
        let node_ptr = loop {
            let mut cur = self.lanes.load(Ordering::Acquire);
            let head = cur;
            while cur != scanned {
                // SAFETY: acquire observes initialized nodes, live until exclusive teardown.
                // The list only grows at its head, so we reach scanned before crossing null.
                let lane = unsafe { &*cur };
                if lane.tid == tid {
                    crate::record::THREAD.capture_lane.set((cid, cur.cast::<()>()));
                    return lane;
                }
                cur = lane.next_lane.load(Ordering::Acquire);
            }
            if let Some(node) = node {
                break Box::into_raw_with_allocator(node).0;
            }
            // Recheck nodes linked by allocator callbacks before publishing a duplicate lane.
            scanned = head;
            node = Some(Box::new_in(Lane::new(tid, self.alloc), self.alloc));
        };
        // Lock-free Treiber push onto `self.lanes`.
        let mut head = self.lanes.load(Ordering::Relaxed);
        loop {
            // SAFETY: `node_ptr` is exclusively ours until published by the CAS below.
            unsafe { (*node_ptr).next_lane.store(head, Ordering::Relaxed) };
            match self.lanes.compare_exchange_weak(head, node_ptr, Ordering::Release, Ordering::Relaxed) {
                Ok(_) => break,
                Err(observed) => head = observed,
            }
        }
        crate::record::THREAD.capture_lane.set((cid, node_ptr.cast::<()>()));
        // SAFETY: `node_ptr` is now published in `self.lanes` and lives until `Capture::drop`.
        unsafe { &*node_ptr }
    }

    /// Freeze one prefix per lane for both passes. Never chase a moving tail.
    fn snapshot<'a>(&'a self, ops: &mut CapVec<&'a Op<A>>) using alloc: Alloc<'_> {
        let mut cur = self.lanes.load(Ordering::Acquire);
        while !cur.is_null() {
            // SAFETY: every published node and chunk lives until exclusive Capture teardown.
            let lane = unsafe { &*cur };
            cur = lane.next_lane.load(Ordering::Acquire);
            let tail = lane.tail.load(Ordering::Acquire);
            let mut chunk_ptr = lane.head.load(Ordering::Acquire);
            while !tail.is_null() && !chunk_ptr.is_null() {
                // SAFETY: `chunk_ptr` was published with `Release` and lives until `Capture::drop`.
                let chunk = unsafe { &*chunk_ptr };
                let len = chunk.len.load(Ordering::Acquire);
                for slot in chunk.ops.iter().take(len) {
                    // SAFETY: published slots are never mutated or moved until exclusive teardown.
                    let published = unsafe { &*slot.get() };
                    // SAFETY: acquiring len observes initialization of every slot below len.
                    let op = unsafe { published.assume_init_ref() };
                    ops.push(op);
                }
                if chunk_ptr == tail || len < CHUNK_CAP {
                    break;
                }
                chunk_ptr = chunk.next.load(Ordering::Acquire);
            }
        }
    }

    /// What it kept, in the order each began: a copy in the capture's allocator.
    pub fn records(&self) -> Vec<Captured<A>, A> {
        let erased = Erased::new(self.alloc);
        let cx = erased.handle();
        let mut ops = LinearGuard::new(CapVec::new(), |v: CapVec<&Op<A>>| v.drop_with(cx));
        with alloc = cx { self.snapshot(&mut ops) };
        let id_to_idx = |id: u64| id.wrapping_sub(1).saturate::<usize>();
        let hint = self.next_id.load(Ordering::Acquire).saturate::<usize>().saturating_sub(1).min(ops.len());
        let storage = with alloc = cx { CapVec::with_capacity(hint) };
        let mut slots = LinearGuard::new(storage, |v: CapVec<Option<Captured<A>>>| v.drop_with(cx));

        // Pass 1: materialize every created span and event indexed by `id - 1`.
        for &op in ops.iter() {
            if let Op::Create(captured) = op {
                let idx = id_to_idx(captured.id);
                if slots.len() <= idx {
                    let additional = idx + 1 - slots.len();
                    with alloc = cx {
                        slots.reserve(additional);
                        while slots.len() <= idx {
                            slots.push(None);
                        }
                    };
                }
                if let Some(slot) = slots.get_mut(idx) {
                    *slot = Some(captured.clone_in(self.alloc));
                }
            }
        }

        // Pass 2: fold enters, field updates and final closes across all threads.
        let mut updates = LinearGuard::new(CapVec::new(), |v: CapVec<_>| v.drop_with(cx));
        for &op in ops.iter() {
            match op {
                Op::Create(_) => {}
                Op::Enter { id } => {
                    if let Some(Some(kept)) = slots.get_mut(id_to_idx(*id)) {
                        kept.entered = kept.entered.saturating_add(1);
                    }
                }
                Op::Record { id, order, fields } => {
                    with alloc = cx { updates.push((*order, *id, fields)) };
                }
                Op::Close { id, tick } => {
                    if let Some(Some(kept)) = slots.get_mut(id_to_idx(*id)) {
                        kept.end = Some((*tick).max(kept.start));
                    }
                }
            }
        }
        // A handle may cross threads repeatedly. Lane creation order says nothing about
        // which value was written last, and the supplied clock may return equal ticks.
        updates.sort_unstable_by_key(|update| update.0);
        for &(_, id, fields) in updates.iter() {
            if let Some(Some(kept)) = slots.get_mut(id_to_idx(id)) {
                for (name, value) in fields.iter() {
                    match kept.fields.iter_mut().find(|it| it.0 == *name) {
                        Some(it) => it.1 = value.clone_in(self.alloc),
                        None => kept.fields.push((*name, value.clone_in(self.alloc))),
                    }
                }
            }
        }

        let mut out = Vec::with_capacity_in(slots.len(), self.alloc);
        for slot in slots.iter_mut() {
            if let Some(kept) = slot.take() {
                out.push(kept);
            }
        }
        out
    }

    /// The first span or event named `name`.
    pub fn named(&self, name: &str) -> Option<Captured<A>> {
        self.records().into_iter().find(|it| it.name == name)
    }

    fn parent(&self, lane: &LocalLane<'_, A>, parent: Parent) -> Option<u64> {
        match parent {
            Parent::Current => loop {
                let id = lane.current_entered()?;
                if self.live_span(id) {
                    return Some(id);
                }
                // A direct sink caller can close a span without sending its exit.
                // Its final handle may have dropped on a different thread.
                lane.pop_entered(id);
            },
            Parent::Root => None,
            Parent::Explicit(id) => (id.into_u64() != 0).then_some(id.into_u64()),
        }
    }

    fn keep(
        &self,
        meta: &'static Metadata<'static>,
        parent: Parent,
        fields: Vec<(&'static str, Kept<A>), A>,
        event: bool,
    ) -> u64 {
        let Some(lane) = self.lane() else { return 0 };
        let start = self.clock.ticks();
        // Reserve only ids whose slot and handle page fit in addressable storage.
        // Zero is never allocated and cannot close a real span.
        let limit = ((usize::MAX >> 1) / size_of::<Option<Captured<A>>>()).widen_to::<u64>();
        let Ok(id) = self.next_id.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| {
            if id <= limit { id.checked_add(1) } else { None }
        }) else {
            crate::record::PROFILE.unrecorded.fetch_add(1, Ordering::Relaxed);
            return 0;
        };
        if !event {
            let Some(count) = self.handle_count(id, true) else { return 0 };
            count.store(1, Ordering::Release);
        }
        let parent = self.parent(&lane, parent);
        let captured = Captured {
            id,
            name: meta.name(),
            target: meta.target(),
            level: *meta.level(),
            event,
            parent,
            fields,
            start,
            end: event.then_some(start),
            entered: 0,
        };
        lane.push(Op::Create(captured), self.alloc);
        id
    }

    // Events share the ID sequence but never own a live span handle.
    fn live_span(&self, id: u64) -> bool {
        matches!(self.handle_count(id, false), Some(count) if count.load(Ordering::Acquire) != 0)
    }

    fn gather(&self) -> Gather<A> {
        Gather { fields: Vec::new_in(self.alloc), alloc: self.alloc }
    }
}

/// Format values before touching the lane, outside all stack borrows.
struct Gather<A: Allocator + Copy> {
    fields: Vec<(&'static str, Kept<A>), A>,
    alloc: A,
}

impl<A: Allocator + Copy> Visit for Gather<A> {
    fn record_i64(&mut self, field: &Field, value: i64) {
        self.fields.push((field.name(), Kept::I64(value)));
    }

    fn record_u64(&mut self, field: &Field, value: u64) {
        self.fields.push((field.name(), Kept::U64(value)));
    }

    fn record_f64(&mut self, field: &Field, value: f64) {
        self.fields.push((field.name(), Kept::F64(value)));
    }

    fn record_bool(&mut self, field: &Field, value: bool) {
        self.fields.push((field.name(), Kept::Bool(value)));
    }

    fn record_i128(&mut self, field: &Field, value: i128) {
        self.fields.push((field.name(), Kept::I128(value)));
    }

    fn record_u128(&mut self, field: &Field, value: u128) {
        self.fields.push((field.name(), Kept::U128(value)));
    }

    fn record_str(&mut self, field: &Field, value: &str) {
        self.fields.push((field.name(), Kept::Text(String::from_str_in(value, self.alloc))));
    }

    fn record_debug(&mut self, field: &Field, value: &dyn fmt::Debug) {
        let mut text = String::new_in(self.alloc);
        if write!(text, "{value:?}").is_err() {
            text.push_str("<format error>");
        }
        self.fields.push((field.name(), Kept::Text(text)));
    }
}

impl<C: Clock, A: Allocator + Copy + Send + Sync> Sink for Capture<C, A> {
    fn enabled(&self, meta: &'static Metadata<'static>) -> bool {
        Level::compiled(*meta.level()) && *meta.level() <= self.most
    }

    fn new_span(&self, span: &Attributes<'_>) -> Id {
        let mut fields = self.gather();
        span.record(&mut fields);
        Id::from_u64(self.keep(span.metadata(), span.parent_of(), fields.fields, false))
    }

    fn record(&self, span: &Id, values: &Record<'_>) {
        if !self.live_span(span.into_u64()) {
            return;
        }
        let mut fields = self.gather();
        values.record(&mut fields);
        let Some(lane) = self.lane() else { return };
        let Some(order) = fresh_id(&self.next_update) else { return };
        lane.push(Op::Record { id: span.into_u64(), order, fields: fields.fields }, self.alloc);
    }

    fn event(&self, event: &Event<'_>) {
        let mut fields = self.gather();
        event.record(&mut fields);
        self.keep(event.metadata(), event.parent_of(), fields.fields, true);
    }

    fn enter(&self, span: &Id) {
        // A chunk allocation can panic after the stack was extended but before the caller
        // receives an enter guard. Roll back that stack entry while unwinding.
        struct Pending<'a, A: Allocator + Copy>(LocalLane<'a, A>, u64);
        impl<A: Allocator + Copy> Drop for Pending<'_, A> {
            fn drop(&mut self) {
                self.0.pop_entered(self.1);
            }
        }
        let id = span.into_u64();
        if !self.live_span(id) {
            return;
        }
        let Some(lane) = self.lane() else { return };
        lane.push_entered(id);
        let pending = Pending(lane, id);
        pending.0.push(Op::Enter { id }, self.alloc);
        core::mem::forget(pending);
    }

    fn exit(&self, span: &Id) {
        if span.into_u64() == 0 {
            return;
        }
        let Some(lane) = self.lane() else { return };
        lane.pop_entered(span.into_u64());
    }

    fn clone_span(&self, span: &Id) -> Id {
        // An invalid clone must never release another handle on drop.
        let Some(count) = self.handle_count(span.into_u64(), false) else { return Id::from_u64(0) };
        match count.fetch_update(Ordering::AcqRel, Ordering::Acquire, |refs| {
            if refs == 0 { None } else { refs.checked_add(1) }
        }) {
            Ok(_) => *span,
            Err(_) => Id::from_u64(0),
        }
    }

    fn try_close(&self, span: Id) -> bool {
        let Some(count) = self.handle_count(span.into_u64(), false) else { return false };
        if count.fetch_update(Ordering::AcqRel, Ordering::Acquire, |refs| refs.checked_sub(1)) != Ok(1) {
            return false;
        }
        let tick = self.clock.ticks();
        // The final handle is already released even if this thread cannot record the close.
        let Some(lane) = self.lane() else { return true };
        lane.push(Op::Close { id: span.into_u64(), tick }, self.alloc);
        true
    }
}

#[cfg(test)]
mod tests {
    use core::sync::atomic::{AtomicU64, Ordering};

    use super::{Capture, Clock, Counter, fresh_id};
    use crate::tests::some;
    use crate::{Attributes, Id, Level, Metadata, Parent, Record, Sink};

    static SPAN: Metadata<'static> = Metadata::new(
        "span", "capture", Level::INFO, None, None, None,
        crate::field::FieldSet::new(&["value"]), crate::Kind::SPAN,
    );

    #[test]
    fn counter_saturates_and_regressing_close_has_zero_duration() {
        let clock = Counter(AtomicU64::new(u64::MAX - 1));
        assert_eq!(clock.ticks(), u64::MAX);
        assert_eq!(clock.ticks(), u64::MAX);
        let cap = Capture::new(clock, blaze_own::testing::heap().shared());
        let span = cap.new_span(&Attributes::new(&SPAN, Parent::Root, &[]));
        cap.clock.0.store(0, Ordering::Relaxed);
        assert!(cap.try_close(span));
        let kept = some(cap.named("span"));
        assert_eq!(kept.start, u64::MAX);
        assert_eq!(kept.end, Some(kept.start));
    }

    #[test]
    fn missing_exit_does_not_hide_the_live_outer_span() {
        let cap = Capture::new(Counter::new(), blaze_own::testing::heap().shared());
        let attrs = Attributes::new(&SPAN, Parent::Current, &[]);
        let outer = cap.new_span(&attrs);
        cap.enter(&outer);
        let inner = cap.new_span(&attrs);
        cap.enter(&inner);
        assert!(cap.try_close(inner));
        let next = cap.new_span(&attrs);
        assert!(cap.try_close(next));
        cap.exit(&inner);
        cap.exit(&outer);
        assert!(cap.try_close(outer));
        let records = cap.records();
        assert_eq!(some(records.as_slice().last()).parent, Some(outer.into_u64()));
    }

    #[test]
    fn stale_and_future_ids_cannot_parent_or_edit_records() {
        let cap = Capture::new(Counter::new(), blaze_own::testing::heap().shared());
        let attrs = Attributes::new(&SPAN, Parent::Current, &[]);
        let first = cap.new_span(&attrs);
        assert!(cap.try_close(first));
        let field = some(SPAN.fields().field("value"));
        for id in [first, Id::from_u64(2)] {
            cap.enter(&id);
            cap.record(&id, &Record::new(field, crate::Value::U64(42)));
        }
        let second = cap.new_span(&attrs);
        assert!(cap.try_close(second));
        let records = cap.records();
        assert_eq!(records.len(), 2);
        for span in records.iter() {
            assert_eq!(span.parent, None);
            assert_eq!(span.entered, 0);
            assert!(span.fields.is_empty());
        }
    }

    #[test]
    fn nested_spans_release_grown_stack_and_handle_pages() {
        let alloc = blaze_own::testing::Counting::new(blaze_own::testing::heap().shared());
        {
            let cap = Capture::new(Counter::new(), &alloc);
            let attrs = Attributes::new(&SPAN, Parent::Current, &[]);
            // Cross both stack growth and page boundaries, including a partially used page.
            for id in 1..=33 {
                let span = cap.new_span(&attrs);
                assert_eq!(span, Id::from_u64(id));
                cap.enter(&span);
            }
            for id in (1..=33).rev() {
                let span = Id::from_u64(id);
                assert_eq!(cap.lane().and_then(|lane| lane.current_entered()), Some(id));
                cap.exit(&span);
                assert!(cap.try_close(span));
                assert!(!cap.try_close(span));
            }
        }
        assert_eq!(alloc.check(), Ok(()));
    }

    #[test]
    fn cache_ids_never_wrap() {
        let next = AtomicU64::new(u64::MAX - 1);
        assert_eq!(fresh_id(&next), Some(u64::MAX - 1));
        assert_eq!(fresh_id(&next), None);
        assert_eq!(next.load(Ordering::Relaxed), u64::MAX);
    }

    /// Dropping a non-leaked `Capture` frees every per-thread lane and chunk cleanly, and a
    /// subsequent `Capture` gets a fresh `capture_id` so the thread-local lane cache never aliases.
    #[test]
    fn capture_drop_and_fresh_instance_do_not_alias_tls_cache() {
        let alloc = blaze_own::testing::heap().shared();
        for round in 0..4u64 {
            let cap = Capture::new(Counter::new(), alloc);
            static META: Metadata<'static> = Metadata::new(
                "drop_test",
                "blaze_trace::capture::tests",
                Level::INFO,
                None,
                None,
                None,
                crate::field::FieldSet::new(&[]),
                crate::Kind::SPAN,
            );
            let id = cap.new_span(&Attributes::new(&META, Parent::Root, &[]));
            cap.enter(&id);
            let invalid = cap.clone_span(&Id::from_u64(u64::MAX));
            cap.enter(&invalid);
            assert_eq!(cap.lane().and_then(|lane| lane.current_entered()), Some(id.into_u64()));
            cap.exit(&invalid);
            assert!(!cap.try_close(invalid));
            cap.exit(&id);
            let clone = cap.clone_span(&id);
            assert!(!cap.try_close(id));
            assert!(cap.records()[0].end.is_none());
            assert!(cap.try_close(clone));
            assert!(!cap.try_close(id));
            let recs = cap.records();
            assert_eq!(recs.len(), 1, "round {round}");
            assert_eq!(recs[0].entered, 1);
            assert!(recs[0].end.is_some());
            drop(cap);
        }
    }
}
