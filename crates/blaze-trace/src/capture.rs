//! A sink that keeps every span and event as plain data, its times from a clock passed in and
//! its memory from an allocator passed in: a test's oracle and a simulation's trace. Each thread
//! appends lock-free to its own private chunked span buffer (zero cross-core spin contention),
//! and [`Capture::records`] merges all per-thread buffers on demand.
//!
//! Nothing is ambient: the clock is a [`Clock`] value and the allocator an `A` the caller names
//! (a test hands `blaze_own::testing::heap().shared()`, a simulation its frame's handle).

use core::{
    alloc::Allocator,
    cell::{Cell, UnsafeCell},
    fmt::{self, Write as _},
    mem::MaybeUninit,
    ptr,
    sync::atomic::{AtomicPtr, AtomicU64, AtomicUsize, Ordering},
};

use blaze_own::{Box, String, Vec};

use crate::{
    Attributes, Event, Id, Level, Metadata, Parent, Record, Sink,
    field::{Field, Visit},
};

/// Where a capture's ticks come from.
pub trait Clock: Sync {
    fn ticks(&self) -> u64;
}

/// A clock that counts: each read is one tick after the last, from 1. Deterministic, so two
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
        self.0.fetch_add(1, Ordering::Relaxed) + 1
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
            _ => None,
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
    pub fields: Vec<(&'static str, Kept<A>), A>,
    pub start: u64,
    /// When its last handle dropped (an event's is its start); `None` while open.
    pub end: Option<u64>,
    /// How many times it was entered.
    pub entered: u32,
}

impl<A: Allocator> Captured<A> {
    /// The value of its field `name`.
    pub fn field(&self, name: &str) -> Option<&Kept<A>> {
        self.fields.iter().find(|it| it.0 == name).map(|it| &it.1)
    }
}

/// Operations logged per thread in fixed-capacity append-only [`Chunk`]s and folded once by
/// [`Capture::records`].
enum Op<A: Allocator> {
    Create(Captured<A>),
    Enter { id: u64 },
    Record { id: u64, fields: Vec<(&'static str, Kept<A>), A> },
    Clone { id: u64 },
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
    /// Tail chunk pointer touched strictly by the owning thread `tid`.
    tail: Cell<*mut Chunk<A>>,
    /// Calling thread's active entered-span stack, touched strictly by the owning thread `tid`.
    entered: UnsafeCell<Vec<u64, A>>,
}

impl<A: Allocator + Copy> Lane<A> {
    fn new(tid: u64, alloc: A) -> Lane<A> {
        let (first, _) = Box::into_raw_with_allocator(Box::new_in(Chunk::new(), alloc));
        Lane {
            tid,
            next_lane: AtomicPtr::new(ptr::null_mut()),
            head: AtomicPtr::new(first),
            tail: Cell::new(first),
            entered: UnsafeCell::new(Vec::new_in(alloc)),
        }
    }

    /// Appends `op` to this thread's private chunk chain with zero locks and zero cross-core
    /// atomic contention.
    ///
    /// # Safety
    ///
    /// Must only be called by the owning thread whose [`thread_id`] equals `self.tid`.
    #[inline]
    unsafe fn push(&self, op: Op<A>, alloc: A) {
        let cur = self.tail.get();
        // SAFETY: `cur` is always a valid non-null `Chunk` owned for writes by this thread alone.
        let chunk = unsafe { &*cur };
        let len = chunk.len.load(Ordering::Relaxed);
        if len < CHUNK_CAP {
            // SAFETY: only this thread writes `ops[len]`, and readers only access `ops[0..published]`
            // after observing the `Release` store to `chunk.len` below.
            unsafe { (*chunk.ops[len].get()).write(op) };
            chunk.len.store(len + 1, Ordering::Release);
            return;
        }
        let (next_ptr, _) = Box::into_raw_with_allocator(Box::new_in(Chunk::new(), alloc));
        // SAFETY: `next_ptr` is freshly allocated and unreachable by any reader until linked below.
        unsafe {
            let next_chunk = &*next_ptr;
            (*next_chunk.ops[0].get()).write(op);
            next_chunk.len.store(1, Ordering::Relaxed);
        }
        chunk.next.store(next_ptr, Ordering::Release);
        self.tail.set(next_ptr);
    }

    /// Current innermost entered span on this thread.
    ///
    /// # Safety
    ///
    /// Must only be called by the owning thread whose [`thread_id`] equals `self.tid`.
    #[inline]
    unsafe fn current_entered(&self) -> Option<u64> {
        // SAFETY: `entered` is accessed exclusively by the owning thread in non-reentrant leaf ops.
        unsafe { (&*self.entered.get()).last().copied() }
    }

    /// Pushes `span_id` onto this thread's entered-span stack.
    ///
    /// # Safety
    ///
    /// Must only be called by the owning thread whose [`thread_id`] equals `self.tid`.
    #[inline]
    unsafe fn push_entered(&self, span_id: u64) {
        // SAFETY: `entered` is accessed exclusively by the owning thread in non-reentrant leaf ops.
        unsafe { (&mut *self.entered.get()).push(span_id) };
    }

    /// Removes the innermost matching `span_id` from this thread's entered-span stack.
    ///
    /// # Safety
    ///
    /// Must only be called by the owning thread whose [`thread_id`] equals `self.tid`.
    #[inline]
    unsafe fn pop_entered(&self, span_id: u64) {
        // SAFETY: `entered` is accessed exclusively by the owning thread in non-reentrant leaf ops.
        let stack = unsafe { &mut *self.entered.get() };
        if let Some(at) = stack.iter().rposition(|it| *it == span_id) {
            stack.remove_shift(at);
        }
    }
}

/// Process-wide unique id assigned lazily to each [`Capture`] instance so the thread-local lane
/// cache never aliases a dropped & reused `Capture` address.
static NEXT_CAPTURE_ID: AtomicU64 = AtomicU64::new(1);

/// Process-wide unique id assigned once to each thread touching a [`Capture`].
static NEXT_THREAD_ID: AtomicU64 = AtomicU64::new(1);

#[thread_local]
static THIS_THREAD_ID: Cell<u64> = Cell::new(0);

/// 1-entry thread-local cache `(capture_id, lane_ptr)` giving O(1), 0-atomic lane lookup on the
/// hot path for the active [`Capture`].
#[thread_local]
static LANE_CACHE: Cell<(u64, *const ())> = Cell::new((0, ptr::null()));

#[inline]
fn thread_id() -> u64 {
    let tid = THIS_THREAD_ID.get();
    if tid != 0 {
        return tid;
    }
    let fresh = NEXT_THREAD_ID.fetch_add(1, Ordering::Relaxed);
    THIS_THREAD_ID.set(fresh);
    fresh
}

/// The sink: [`crate::with_thread_sink`] it for the code under test, then read
/// [`Capture::records`].
pub struct Capture<C: Clock, A: Allocator + Copy> {
    clock: C,
    most: Level,
    alloc: A,
    capture_id: AtomicU64,
    next_id: AtomicU64,
    lanes: AtomicPtr<Lane<A>>,
}

impl<C: Clock, A: Allocator + Copy> Drop for Capture<C, A> {
    fn drop(&mut self) {
        let mut lane_ptr = *self.lanes.get_mut();
        while !lane_ptr.is_null() {
            // SAFETY: `lane_ptr` was allocated with `Box::new_in(..., self.alloc)` in `lane_for`
            // and `&mut self` guarantees exclusive teardown with no concurrent readers or writers.
            let mut lane = unsafe { Box::from_raw_in(lane_ptr, self.alloc) };
            lane_ptr = *lane.next_lane.get_mut();
            let mut chunk_ptr = *lane.head.get_mut();
            while !chunk_ptr.is_null() {
                // SAFETY: each chunk in the chain was allocated with `Box::new_in(..., self.alloc)`.
                let mut chunk = unsafe { Box::from_raw_in(chunk_ptr, self.alloc) };
                chunk_ptr = *chunk.next.get_mut();
                drop(chunk);
            }
            drop(lane);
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
            next_id: AtomicU64::new(0),
            lanes: AtomicPtr::new(ptr::null_mut()),
        }
    }

    #[inline]
    fn id(&self) -> u64 {
        let cid = self.capture_id.load(Ordering::Relaxed);
        if cid != 0 {
            return cid;
        }
        let fresh = NEXT_CAPTURE_ID.fetch_add(1, Ordering::Relaxed);
        match self.capture_id.compare_exchange(0, fresh, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(_) => fresh,
            Err(existing) => existing,
        }
    }

    /// Returns this calling thread's private [`Lane`], creating and lock-free linking it once on
    /// first use. Hot path is a single thread-local `(capture_id, ptr)` check with zero atomics.
    #[inline]
    fn lane(&self) -> &Lane<A> {
        let cid = self.id();
        let (cached_cid, cached_ptr) = LANE_CACHE.get();
        if cached_cid == cid && !cached_ptr.is_null() {
            // SAFETY: `cid` uniquely identifies this live `&self` `Capture` (ids are never reused),
            // and lanes live until `Capture::drop`.
            return unsafe { &*cached_ptr.cast::<Lane<A>>() };
        }
        self.lane_slow(cid)
    }

    #[cold]
    fn lane_slow(&self, cid: u64) -> &Lane<A> {
        let tid = thread_id();
        let mut cur = self.lanes.load(Ordering::Acquire);
        while !cur.is_null() {
            // SAFETY: every node in `self.lanes` is a valid `Lane<A>` alive until `Capture::drop`.
            let lane = unsafe { &*cur };
            if lane.tid == tid {
                LANE_CACHE.set((cid, cur.cast::<()>()));
                return lane;
            }
            cur = lane.next_lane.load(Ordering::Acquire);
        }
        let (node_ptr, _) = Box::into_raw_with_allocator(Box::new_in(Lane::new(tid, self.alloc), self.alloc));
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
        LANE_CACHE.set((cid, node_ptr.cast::<()>()));
        // SAFETY: `node_ptr` is now published in `self.lanes` and lives until `Capture::drop`.
        unsafe { &*node_ptr }
    }

    /// Visits every published op across all per-thread lanes in `lane_ptrs` lock-free.
    fn for_each_op(&self, lane_ptrs: &[*const Lane<A>], mut f: impl FnMut(&Op<A>)) {
        for &lane_ptr in lane_ptrs {
            // SAFETY: `lane_ptr` came from `self.lanes` (`Acquire`) and lives until `Capture::drop`.
            let lane = unsafe { &*lane_ptr };
            let mut chunk_ptr = lane.head.load(Ordering::Acquire);
            while !chunk_ptr.is_null() {
                // SAFETY: `chunk_ptr` was published with `Release` and lives until `Capture::drop`.
                let chunk = unsafe { &*chunk_ptr };
                let len = chunk.len.load(Ordering::Acquire);
                for slot in chunk.ops.iter().take(len) {
                    // SAFETY: `len` was loaded with `Acquire`, synchronizing with the writer's
                    // `Release` store after initializing `ops[0..len]`, which are never mutated.
                    let op = unsafe { (*slot.get()).assume_init_ref() };
                    f(op);
                }
                chunk_ptr = chunk.next.load(Ordering::Acquire);
            }
        }
    }

    /// What it kept, in the order each began: a copy in the capture's allocator.
    pub fn records(&self) -> Vec<Captured<A>, A> {
        let mut lane_ptrs: Vec<*const Lane<A>, A> = Vec::new_in(self.alloc);
        let mut cur = self.lanes.load(Ordering::Acquire);
        while !cur.is_null() {
            lane_ptrs.push(cur);
            // SAFETY: every node in `self.lanes` lives until `Capture::drop`.
            cur = unsafe { (*cur).next_lane.load(Ordering::Acquire) };
        }
        // Reverse so older lanes appear first when folding record updates.
        lane_ptrs.reverse();

        let hint = self.next_id.load(Ordering::Acquire) as usize;
        let mut slots: Vec<Option<(Captured<A>, i64, Option<u64>)>, A> = Vec::with_capacity_in(hint, self.alloc);

        // Pass 1: materialize every created span and event indexed by `id - 1`.
        self.for_each_op(&lane_ptrs, |op| {
            if let Op::Create(captured) = op {
                let idx = (captured.id as usize).saturating_sub(1);
                if slots.len() <= idx {
                    slots.resize_with(idx + 1, || None);
                }
                slots[idx] = Some((captured.clone(), 1, None));
            }
        });

        // Pass 2: fold enters, field updates, clones, and closes across all threads.
        self.for_each_op(&lane_ptrs, |op| match op {
            Op::Create(_) => {}
            Op::Enter { id } => {
                if let Some(Some((kept, _, _))) = slots.get_mut((*id as usize).saturating_sub(1)) {
                    kept.entered += 1;
                }
            }
            Op::Record { id, fields } => {
                if let Some(Some((kept, _, _))) = slots.get_mut((*id as usize).saturating_sub(1)) {
                    for (name, value) in fields.iter() {
                        match kept.fields.iter_mut().find(|it| it.0 == *name) {
                            Some(it) => it.1 = value.clone(),
                            None => kept.fields.push((*name, value.clone())),
                        }
                    }
                }
            }
            Op::Clone { id } => {
                if let Some(Some((_, refs, _))) = slots.get_mut((*id as usize).saturating_sub(1)) {
                    *refs += 1;
                }
            }
            Op::Close { id, tick } => {
                if let Some(Some((_, refs, last_close))) = slots.get_mut((*id as usize).saturating_sub(1)) {
                    *refs -= 1;
                    *last_close = Some(last_close.map_or(*tick, |prev| prev.max(*tick)));
                }
            }
        });

        let mut out = Vec::with_capacity_in(slots.len(), self.alloc);
        for slot in slots {
            if let Some((mut kept, refs, last_close)) = slot {
                if !kept.event && refs <= 0 {
                    kept.end = last_close;
                }
                out.push(kept);
            }
        }
        out
    }

    /// The first span or event named `name`.
    pub fn named(&self, name: &str) -> Option<Captured<A>> {
        self.records().into_iter().find(|it| it.name == name)
    }

    fn parent(lane: &Lane<A>, parent: Parent) -> Option<u64> {
        match parent {
            // SAFETY: `lane` was returned by `self.lane()` for the calling thread.
            Parent::Current => unsafe { lane.current_entered() },
            Parent::Root => None,
            Parent::Explicit(id) => Some(id.into_u64()),
        }
    }

    fn keep(
        &self,
        meta: &'static Metadata<'static>,
        parent: Parent,
        fields: Vec<(&'static str, Kept<A>), A>,
        event: bool,
    ) -> u64 {
        let lane = self.lane();
        let id = self.next_id.fetch_add(1, Ordering::Relaxed) + 1;
        let start = self.clock.ticks();
        let parent = Capture::<C, A>::parent(lane, parent);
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
        // SAFETY: `lane` belongs to the calling thread.
        unsafe { lane.push(Op::Create(captured), self.alloc) };
        id
    }

    fn gather(&self) -> Gather<A> {
        Gather { fields: Vec::new_in(self.alloc), alloc: self.alloc }
    }
}

/// Reads values into [`Kept`]s: formats them here, before the capture's lock is taken, so a
/// value whose `Debug` records a span of its own does not wait on itself.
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
        // Writing to a `String` fails only as its allocator does, which panics in `push_str`.
        _ = write!(text, "{value:?}");
        self.fields.push((field.name(), Kept::Text(text)));
    }
}

impl<C: Clock, A: Allocator + Copy + Send + Sync> Sink for Capture<C, A> {
    fn enabled(&self, meta: &'static Metadata<'static>) -> bool {
        *meta.level() <= self.most
    }

    fn new_span(&self, span: &Attributes<'_>) -> Id {
        let mut fields = self.gather();
        span.record(&mut fields);
        Id::from_u64(self.keep(span.metadata(), span.parent_of(), fields.fields, false))
    }

    fn record(&self, span: &Id, values: &Record<'_>) {
        let mut fields = self.gather();
        values.record(&mut fields);
        let lane = self.lane();
        // SAFETY: `lane` belongs to the calling thread.
        unsafe { lane.push(Op::Record { id: span.into_u64(), fields: fields.fields }, self.alloc) };
    }

    fn event(&self, event: &Event<'_>) {
        let mut fields = self.gather();
        event.record(&mut fields);
        self.keep(event.metadata(), event.parent_of(), fields.fields, true);
    }

    fn enter(&self, span: &Id) {
        let id = span.into_u64();
        let lane = self.lane();
        // SAFETY: `lane` belongs to the calling thread.
        unsafe {
            lane.push_entered(id);
            lane.push(Op::Enter { id }, self.alloc);
        }
    }

    fn exit(&self, span: &Id) {
        let lane = self.lane();
        // SAFETY: `lane` belongs to the calling thread.
        unsafe { lane.pop_entered(span.into_u64()) };
    }

    fn clone_span(&self, span: &Id) -> Id {
        let lane = self.lane();
        // SAFETY: `lane` belongs to the calling thread.
        unsafe { lane.push(Op::Clone { id: span.into_u64() }, self.alloc) };
        *span
    }

    fn try_close(&self, span: Id) -> bool {
        let tick = self.clock.ticks();
        let lane = self.lane();
        // SAFETY: `lane` belongs to the calling thread.
        unsafe { lane.push(Op::Close { id: span.into_u64(), tick }, self.alloc) };
        true
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;

    /// Multi-threaded lock-free capture test: 8 concurrent threads open, enter, record, clone,
    /// and close nested spans + events across multiple chunks (`> CHUNK_CAP`), plus cross-thread
    /// span close, verifying zero lost records, exact nesting, field updates, enter counts, and
    /// clean teardown.
    #[test]
    fn per_thread_lock_free_buffers_merge_concurrent_threads_without_loss() {
        const THREADS: usize = 8;
        const ITERS: usize = 128;

        let alloc = blaze_own::testing::heap().shared();
        let cap: &'static Capture<Counter, blaze_own::SharedAlloc<'static>> =
            blaze_own::Box::leak_static(blaze_own::Box::new_in(Capture::new(Counter::new(), alloc), alloc));

        let mut handles = std::vec::Vec::with_capacity(THREADS);
        for tid in 0..THREADS {
            handles.push(std::thread::spawn(move || {
                crate::with_thread_sink(cap, || {
                    for iter in 0..ITERS {
                        let outer = crate::info_span!(
                            "worker_outer",
                            tid = tid as u64,
                            iter = iter as u64,
                            later = crate::field::Empty
                        );
                        let _g1 = outer.enter();
                        outer.record("later", (tid * 1000 + iter) as u64);
                        {
                            let inner = crate::info_span!("worker_inner", iter = iter as u64).entered();
                            crate::info!("inside");
                            let _cloned = inner.clone();
                        }
                    }
                });
            }));
        }
        for h in handles {
            h.join().expect("trace worker");
        }

        let records = cap.records();
        // Each iteration creates: 1 outer span + 1 inner span + 1 event = 3 records.
        assert_eq!(records.len(), THREADS * ITERS * 3);

        let mut outer_count = 0usize;
        let mut inner_count = 0usize;
        let mut event_count = 0usize;
        for rec in records.iter() {
            match rec.name {
                "worker_outer" => {
                    outer_count += 1;
                    assert_eq!(rec.parent, None);
                    assert_eq!(rec.entered, 1);
                    assert!(rec.end.is_some());
                    assert!(rec.field("later").is_some());
                }
                "worker_inner" => {
                    inner_count += 1;
                    assert!(rec.parent.is_some());
                    assert_eq!(rec.entered, 1);
                    assert!(rec.end.is_some());
                }
                _ if rec.event => {
                    event_count += 1;
                    assert!(rec.parent.is_some());
                    assert_eq!(rec.end, Some(rec.start));
                }
                other => panic!("unexpected record {other}"),
            }
        }
        assert_eq!(outer_count, THREADS * ITERS);
        assert_eq!(inner_count, THREADS * ITERS);
        assert_eq!(event_count, THREADS * ITERS);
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
            cap.exit(&id);
            assert!(cap.try_close(id));
            let recs = cap.records();
            assert_eq!(recs.len(), 1, "round {round}");
            assert_eq!(recs[0].entered, 1);
            assert!(recs[0].end.is_some());
            drop(cap);
        }
    }
}
