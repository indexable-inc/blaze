//! Weak memory and races. Each atomic keeps its stores in modification order. A load
//! branches over existing stores allowed by coherence, SC order and yield progress.
//! Atomic stores retain the clocks published by their C++20 release sequences. Non-atomic
//! accesses are checked against the accessing thread's happens-before clock.

use core::sync::atomic::Ordering;
use std::collections::VecDeque;

use super::{At, Object, Runtime};
use crate::clock::{Clock, MAX_THREADS, Stamp, Tid};

/// Each history entry retains the pointer that was actually stored. CAS
/// compares addresses, but equal addresses can carry different provenance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Value {
    Bits(u64),
    Pointer(*mut ()),
}

/// Initial scratch capacity. The history grows to retain every coherent candidate.
pub(crate) const HISTORY: usize = 128;

const UNSEEN: u32 = u32::MAX;
const _: () = assert!(MAX_THREADS <= core::mem::size_of::<u8>() * 8, "weak CAS needs one bit per thread");

#[derive(Clone, Debug)]
pub(crate) struct Store {
    value: Value,
    stamp: Stamp,
    /// What a load that reads it acquires.
    sync: Clock,
    /// An SC operation observed this store, or an access before an SC fence did.
    sc_visible: bool,
    /// First SC fence per thread that constrained later loads to this store or newer.
    fenced: [u32; MAX_THREADS],
    /// Threads that have taken a spurious weak CAS failure on this source.
    spurious: u8,
    /// Each thread's clock at its first load of it.
    loaded: [u32; MAX_THREADS],
}

impl Store {
    fn initial(value: Value) -> Store {
        Store {
            value,
            stamp: Stamp::INIT,
            sync: Clock::ZERO,
            sc_visible: false,
            fenced: [UNSEEN; MAX_THREADS],
            spurious: 0,
            loaded: [UNSEEN; MAX_THREADS],
        }
    }

    /// A load that happens before `clock` read it. Every lane is compared (a vector compare).
    fn read_before(&self, clock: &Clock) -> bool {
        self.loaded
            .iter()
            .zip(clock.0)
            .fold(false, |any, (&at, now)| any | ((at != UNSEEN) & (at <= now)))
    }
}

/// An atomic's state beside its stores (which are in [`Runtime::histories`] at its index).
pub(crate) struct Atomic {
    /// The last non-atomic write (its initial value, or `get_mut`), and where.
    plain: Stamp,
    plain_at: Option<At>,
    /// Each thread's last atomic access, and where.
    accessed: Clock,
    written: Clock,
    accessed_at: [Option<At>; MAX_THREADS],
    /// `get_mut` handed out the value: the next access starts the history again from it.
    pub(crate) dirty: bool,
}

#[derive(Clone)]
pub(crate) struct Cell {
    pub(crate) active: [(u32, u32); MAX_THREADS],
    write: Stamp,
    write_at: Option<At>,
    reads: Clock,
    reads_at: [Option<At>; MAX_THREADS],
}

impl Cell {
    pub(crate) fn new() -> Cell {
        Cell {
            active: [(0, 0); MAX_THREADS],
            write: Stamp::INIT,
            write_at: None,
            reads: Clock::ZERO,
            reads_at: [None; MAX_THREADS],
        }
    }
}

fn acquires(ord: Ordering) -> bool {
    matches!(ord, Ordering::Acquire | Ordering::AcqRel | Ordering::SeqCst)
}

fn releases(ord: Ordering) -> bool {
    matches!(ord, Ordering::Release | Ordering::AcqRel | Ordering::SeqCst)
}

fn place(at: Option<At>) -> String {
    // alloc: a finding's or an error's text, made once, when the model stops
    at.map_or_else(|| "its creation".to_owned(), |at| at.to_string())
}

/// Starts the history at `index` again from one initial store, keeping its capacity.
fn restart(histories: &mut Vec<VecDeque<Store>>, index: usize, value: Value) {
    if histories.len() <= index {
        histories.resize_with(index + 1, VecDeque::new);
    }
    let Some(stores) = histories.get_mut(index) else {
        crate::fail("blaze-check: missing history after resize")
    };
    stores.clear();
    stores.push_back(Store::initial(value));
}

impl Runtime {
    /// The atomic `id` names, made with the value `initial` holds now if it names none.
    pub(crate) fn atomic(&mut self, id: &core::sync::atomic::AtomicU64, initial: Value) -> u32 {
        self.object(id, |rt| {
            let index = rt.objects.len();
            restart(&mut rt.histories, index, initial);
            Object::Atomic(Atomic {
                plain: Stamp::INIT,
                plain_at: None,
                accessed: Clock::ZERO,
                written: Clock::ZERO,
                accessed_at: [None; MAX_THREADS],
                dirty: false,
            })
        })
    }

    fn atomic_mut(&mut self, obj: u32) -> Result<&mut Atomic, String> {
        match self.object_mut(obj)? {
            Object::Atomic(atomic) => Ok(atomic),
            Object::Fence
            | Object::Park
            | Object::Cell(_)
            | Object::Mutex(_)
            | Object::RwLock(_)
            | Object::Condvar(_)
            | Object::Once(_) => Err(String::from("blaze-check: an atomic operation on another object")),
        }
    }

    /// Checks an atomic access against the last non-atomic write, records it, and starts the
    /// history again from `real` if `get_mut` changed the value.
    fn atomic_access(&mut self, obj: u32, thread: Tid, at: At, real: Value) -> Result<(), String> {
        let clock = self.thread(thread)?.clock;
        let atomic = self.atomic_mut(obj)?;
        if !atomic.plain.before(&clock) {
            let (writer, plain_at) = (atomic.plain.thread, atomic.plain_at);
            // alloc: a finding's or an error's text, made once, when the model stops
            return Err(format!(
                "data race: an atomic access at {at} by thread {thread} races with a non-atomic \
                 write (`get_mut`) at {} by thread {writer}",
                place(plain_at)
            ));
        }
        let dirty = core::mem::replace(&mut atomic.dirty, false);
        atomic.accessed.set(thread, clock.get(thread));
        *atomic.accessed_at.get_mut(thread).ok_or("invalid atomic access lane")? = Some(at);
        if dirty {
            restart(&mut self.histories, crate::index(obj), real);
        }
        Ok(())
    }

    /// An atomic load: which store it reads is a branch (Miri's `fetch_store`).
    pub(crate) fn load(
        &mut self,
        obj: u32,
        ord: Ordering,
        at: At,
        real: Value,
    ) -> Result<Value, String> {
        let thread = self.current();
        self.atomic_access(obj, thread, at, real)?;
        let index = self.choose_read(obj, ord, None)?.ok_or("a load has no success branch")?;
        self.observe(obj, index, ord)
    }

    /// A successful CAS takes the newest matching store only. A failure is a load, so
    /// an older coherent mismatch is a candidate even when the newest value matches.
    pub(crate) fn cas(
        &mut self,
        obj: u32,
        success: Ordering,
        failure: Ordering,
        at: At,
        real: Value,
        current: Value,
        new: Value,
        weak: bool,
    ) -> Result<Result<Value, Value>, String> {
        let thread = self.current();
        self.atomic_access(obj, thread, at, real)?;
        if let Some(index) = self.choose_read(obj, failure, Some((current, weak)))? {
            let old = self.observe(obj, index, failure)?;
            if old == current {
                let store = self.histories.get_mut(crate::index(obj)).and_then(|stores| stores.get_mut(index))
                    .ok_or("missing CAS store")?;
                store.spurious |= 1 << thread;
            }
            return Ok(Err(old));
        }
        self.rmw(obj, success, failure, at, real, |_| Some(new))
    }

    /// None selects a successful CAS, the first branch when available.
    fn choose_read(
        &mut self,
        obj: u32,
        ord: Ordering,
        cas: Option<(Value, bool)>,
    ) -> Result<Option<usize>, String> {
        let thread = self.current();
        let th = self.threads.get(thread).ok_or("invalid load thread")?;
        let stores = self.histories.get(crate::index(obj)).ok_or("missing atomic history")?;
        let latest = stores.back().ok_or("empty atomic history")?;
        let newest = stores.len() - 1;
        let success = usize::from(cas.is_some_and(|(expected, _)| latest.value == expected));
        self.candidates.clear();
        for (index, store) in stores.iter().enumerate().rev() {
            // Bound retries to one spurious failure per source store and thread.
            let include = match cas {
                None => true,
                Some((expected, weak)) => {
                    store.value != expected || (weak && store.spurious & (1 << thread) == 0)
                }
            };
            // A yielding spin loop must eventually see a newer store.
            let seen = *store.loaded.get(thread).ok_or("invalid load lane")?;
            let stale =
                index != newest && seen != UNSEEN && th.last_yield.is_some_and(|it| seen <= it);
            if include && !stale {
                self.candidates.push(index);
            }
            // An SC observation constrains the entire earlier modification-order prefix,
            // including non-SC stores by unrelated threads.
            if store.stamp.before(&th.clock)
                || store.read_before(&th.clock)
                || (ord == Ordering::SeqCst && store.sc_visible)
                || store.fenced.iter().zip(th.clock.0).any(|(&at, now)| at != UNSEEN && at <= now)
            {
                break;
            }
        }
        let len = success + self.candidates.len();
        if len == 0 {
            return Err(format!("atomic {obj} has no coherent read choice"));
        }
        let len = u16::try_from(len).map_err(|error| {
            format!("atomic {obj} has {len} read choices, exceeding the replay format: {error}")
        })?;
        let choice = self.path.branch_load(len).map_err(|stuck| self.stuck(stuck))?;
        match choice.checked_sub(success) {
            Some(index) => self.candidates.get(index).copied().map(Some)
                .ok_or_else(|| format!("atomic {obj} has no read choice {choice}")),
            None => Ok(None),
        }
    }

    fn observe(&mut self, obj: u32, index: usize, ord: Ordering) -> Result<Value, String> {
        let thread = self.current();
        let th = self.threads.get_mut(thread).ok_or("invalid load thread")?;
        let store = self.histories.get_mut(crate::index(obj)).and_then(|stores| stores.get_mut(index))
            .ok_or("missing observed store")?;
        let loaded = store.loaded.get_mut(thread).ok_or("invalid load lane")?;
        if *loaded == UNSEEN {
            *loaded = th.clock.get(thread);
        }
        store.sc_visible |= ord == Ordering::SeqCst;
        match acquires(ord) {
            true => th.clock.join(&store.sync),
            false => th.fence_acquire.join(&store.sync),
        }
        Ok(store.value)
    }

    /// An atomic store, last in modification order (Miri's `store_impl`).
    pub(crate) fn store(
        &mut self,
        obj: u32,
        value: Value,
        ord: Ordering,
        at: At,
        real: Value,
    ) -> Result<(), String> {
        let thread = self.current();
        self.atomic_access(obj, thread, at, real)?;
        self.push_store(obj, thread, value, ord, false)
    }

    fn push_store(&mut self, obj: u32, thread: Tid, value: Value, ord: Ordering, rmw: bool) -> Result<(), String> {
        let th = self.thread(thread)?;
        let clock = th.clock;
        let mut sync = if releases(ord) { clock } else { th.fence_release };
        self.atomic_mut(obj)?.written.set(thread, clock.get(thread));
        let stores = self.histories.get_mut(crate::index(obj)).ok_or("missing atomic history")?;
        // Rust follows C++20: only an RMW carries forward the release sequences
        // of the store it read, even when the same thread wrote both values.
        if rmw {
            let previous = stores.back().ok_or("empty RMW history")?;
            sync.join(&previous.sync);
        }
        // Before the first spawn all future threads inherit this store.
        // Coherence excludes the entire older prefix, including for CAS failure.
        if self.threads.len() == 1 {
            stores.clear();
        }
        stores.push_back(Store {
            value,
            stamp: Stamp { thread: super::thread_id(thread), at: clock.get(thread) },
            sync,
            sc_visible: ord == Ordering::SeqCst,
            fenced: [UNSEEN; MAX_THREADS],
            spurious: 0,
            loaded: [UNSEEN; MAX_THREADS],
        });
        Ok(())
    }

    /// A read-modify-write, or a compare-exchange: it reads the newest store. `f` gives the
    /// value to write, or `None` (a failed compare-exchange: a load with `failure`).
    pub(crate) fn rmw(
        &mut self,
        obj: u32,
        success: Ordering,
        failure: Ordering,
        at: At,
        real: Value,
        f: impl FnOnce(Value) -> Option<Value>,
    ) -> Result<Result<Value, Value>, String> {
        let thread = self.current();
        self.atomic_access(obj, thread, at, real)?;
        let stores = self.histories.get(crate::index(obj)).ok_or("missing RMW history")?;
        let newest = stores.back().ok_or("empty RMW history")?;
        let index = stores.len() - 1;
        let old = newest.value;
        let new = f(old);
        let ord = if new.is_some() { success } else { failure };
        self.observe(obj, index, ord)?;
        let Some(new) = new else { return Ok(Err(old)) };
        self.push_store(obj, thread, new, success, true)?;
        Ok(Ok(old))
    }

    /// SC order constrains reads without creating happens-before between unrelated fences.
    pub(crate) fn fence(&mut self, ord: Ordering) {
        let thread = self.tick();
        let Some(th) = self.threads.get_mut(thread) else {
            self.record_failure(String::from("invalid fence thread"));
            return;
        };
        if ord != Ordering::Release {
            th.clock.join(&th.fence_acquire);
        }
        if ord == Ordering::SeqCst {
            for stores in &mut self.histories {
                for store in stores {
                    store.sc_visible |= store.stamp.before(&th.clock) || store.read_before(&th.clock);
                    let Some(fenced) = store.fenced.get_mut(thread) else {
                        self.finding.get_or_insert_with(|| String::from("invalid fence lane"));
                        return;
                    };
                    if store.sc_visible && *fenced == UNSEEN {
                        *fenced = th.clock.get(thread);
                    }
                }
            }
        }
        if ord != Ordering::Acquire {
            th.fence_release = th.clock;
        }
    }

    /// `get_mut`: a non-atomic write, which every atomic access must happen before. Gives the
    /// newest value, which the caller writes where `&mut` points.
    pub(crate) fn plain_write(&mut self, obj: u32, at: At, real: Value) -> Result<Value, String> {
        let thread = self.tick();
        let clock = self.thread(thread)?.clock;
        let atomic = self.atomic_mut(obj)?;
        if !atomic.plain.before(&clock) {
            return Err(format!(
                "data race: get_mut at {at} races with get_mut at {}",
                place(atomic.plain_at)
            ));
        }
        if let Some(other) = clock.behind(&atomic.accessed) {
            // alloc: a finding's or an error's text, made once, when the model stops
            return Err(format!(
                "data race: a non-atomic write (`get_mut`) at {at} by thread {thread} races with an \
                 atomic access at {} by thread {other}",
                place(*atomic.accessed_at.get(other).ok_or("invalid atomic access lane")?)
            ));
        }
        atomic.plain = Stamp { thread: super::thread_id(thread), at: clock.get(thread) };
        atomic.plain_at = Some(at);
        if core::mem::replace(&mut atomic.dirty, true) {
            return Ok(real);
        }
        self.histories.get(crate::index(obj)).and_then(|stores| stores.back())
            .map(|store| store.value).ok_or_else(|| format!("atomic {obj} has no store"))
    }

    /// `into_inner`: a non-atomic read of the newest value, which every store must happen
    /// before.
    pub(crate) fn plain_read(&mut self, obj: u32, at: At, real: Value) -> Result<Value, String> {
        let thread = self.tick();
        let clock = self.thread(thread)?.clock;
        let atomic = self.atomic_mut(obj)?;
        if !atomic.plain.before(&clock) {
            return Err(format!(
                "data race: into_inner at {at} races with get_mut at {}",
                place(atomic.plain_at)
            ));
        }
        if let Some(writer) = clock.behind(&atomic.written) {
            return Err(format!(
                "data race: a non-atomic read (`into_inner`) at {at} by thread {thread} races \
                 with an atomic store by thread {writer}"
            ));
        }
        if atomic.dirty {
            return Ok(real);
        }
        self.histories.get(crate::index(obj)).and_then(|stores| stores.back())
            .map(|store| store.value).ok_or_else(|| format!("atomic {obj} has no store"))
    }

    pub(crate) fn cell_mut(&mut self, obj: u32) -> Result<&mut Cell, String> {
        match self.object_mut(obj)? {
            Object::Cell(cell) => Ok(cell),
            Object::Fence
            | Object::Park
            | Object::Atomic(_)
            | Object::Mutex(_)
            | Object::RwLock(_)
            | Object::Condvar(_)
            | Object::Once(_) => Err(String::from("blaze-check: a cell access to another object")),
        }
    }

    /// A read of an `UnsafeCell`: the last write must happen before it.
    pub(crate) fn cell_read(&mut self, obj: u32, at: At) -> Result<(), String> {
        let thread = self.tick();
        let clock = self.thread(thread)?.clock;
        // alloc: called only to report a race
        self.cell_mut(obj)?.read(thread, &clock, at, &|| "an `UnsafeCell`".to_owned())
    }

    /// A write of an `UnsafeCell`: the last write and every read must happen before it.
    pub(crate) fn cell_write(&mut self, obj: u32, at: At) -> Result<(), String> {
        let thread = self.tick();
        let clock = self.thread(thread)?.clock;
        // alloc: called only to report a race
        self.cell_mut(obj)?.write(thread, &clock, at, Bytes::Write, &|| "an `UnsafeCell`".to_owned())
    }

    /// A non-atomic access of the bytes `addr..addr + len` (`cell::read`, `write`, `free`),
    /// checked as a cell's against every span of them, to the byte.
    pub(crate) fn bytes_access(
        &mut self,
        addr: usize,
        len: usize,
        at: At,
        kind: Bytes,
    ) -> Result<(), String> {
        let Some(end) = addr.checked_add(len) else {
            // alloc: a finding's or an error's text, made once, when the model stops
            return Err(format!(
                "`cell::{kind:?}` at {at} of {len} bytes wraps the address space"
            ));
        };
        if len == 0 {
            return Ok(());
        }
        let thread = self.tick();
        let clock = self.thread(thread)?.clock;
        self.bytes.split(addr);
        self.bytes.split(end);
        let (from, to) = self.bytes.range(addr, end);
        for span in self.bytes.spans.get_mut(from..to).ok_or("invalid byte access range")? {
            // The splits above confine each span to this access. Report offsets so
            // replaying in a different address space gives the same diagnostic.
            let start = span.start - addr;
            let stop = span.end - addr;
            // alloc: called only to report a race
            let what = || format!("bytes {start}..{stop} of the {len}-byte access");
            if span.freed {
                let found = match kind {
                    Bytes::Read => "use after free: a read",
                    Bytes::Free => "double free: a free",
                    Bytes::Write => continue,
                };
                // alloc: a finding's or an error's text, made once, when the model stops
                return Err(format!(
                    "{found} at {at} by thread {thread} of {} freed at {} by thread {}",
                    what(),
                    place(span.shadow.write_at),
                    span.shadow.write.thread
                ));
            }
            match kind {
                Bytes::Read => span.shadow.read(thread, &clock, at, &what)?,
                Bytes::Write | Bytes::Free => span.shadow.write(thread, &clock, at, kind, &what)?,
            }
        }
        match kind {
            Bytes::Read => self.bytes.fill(addr, end, thread, &clock, at)?,
            // A write over freed bytes is a new allocation there: the allocator that reused them
            // ordered it after the free, out of the model's sight.
            Bytes::Write | Bytes::Free => {
                let mut shadow = Cell::new();
                shadow.write = Stamp { thread: super::thread_id(thread), at: clock.get(thread) };
                shadow.write_at = Some(at);
                self.bytes.replace(
                    addr,
                    end,
                    Span { start: addr, end, shadow, freed: kind == Bytes::Free },
                )?;
            }
        }
        Ok(())
    }
}

impl Cell {
    fn read(
        &mut self,
        thread: Tid,
        clock: &Clock,
        at: At,
        what: &impl Fn() -> String,
    ) -> Result<(), String> {
        if !self.write.before(clock) {
            // alloc: a finding's or an error's text, made once, when the model stops
            return Err(format!(
                "data race on {}: a read at {at} by thread {thread} races with the write at {} by \
                 thread {}",
                what(),
                place(self.write_at),
                self.write.thread
            ));
        }
        self.reads.set(thread, clock.get(thread));
        *self.reads_at.get_mut(thread).ok_or("invalid cell read lane")? = Some(at);
        Ok(())
    }

    fn write(
        &mut self,
        thread: Tid,
        clock: &Clock,
        at: At,
        kind: Bytes,
        what: &impl Fn() -> String,
    ) -> Result<(), String> {
        // A free is checked as a write, and named as what it is: one racing a read is a use
        // after reclaim.
        let access = if kind == Bytes::Free { "free" } else { "write" };
        if !self.write.before(clock) {
            // alloc: a finding's or an error's text, made once, when the model stops
            return Err(format!(
                "data race on {}: a {access} at {at} by thread {thread} races with the write at \
                 {} by thread {}",
                what(),
                place(self.write_at),
                self.write.thread
            ));
        }
        if let Some(other) = clock.behind(&self.reads) {
            // alloc: a finding's or an error's text, made once, when the model stops
            return Err(format!(
                "data race on {}: a {access} at {at} by thread {thread} races with the read at {} \
                 by thread {other}",
                what(),
                place(*self.reads_at.get(other).ok_or("invalid cell read lane")?)
            ));
        }
        self.write = Stamp { thread: super::thread_id(thread), at: clock.get(thread) };
        self.write_at = Some(at);
        Ok(())
    }
}

/// What a `cell::read`, `write` or `free` of raw bytes does.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Bytes {
    Read,
    Write,
    Free,
}

/// A run of bytes `start..end` with one shadow: every byte in it was last written, and read by
/// each thread, at the same events.
#[derive(Clone)]
pub(crate) struct Span {
    start: usize,
    end: usize,
    shadow: Cell,
    /// Freed by `cell::free`: a read is a use after free, a write a new allocation.
    freed: bool,
}

/// The tracked raw bytes of an execution, as runs sorted by their first address, none
/// overlapping: a write of a whole buffer is one run, and a run is split only where accesses
/// differ (an interval map, where a shadow per byte or per 8-byte granule would cost an entry
/// each, or race falsely across a published boundary inside a granule). A sorted `Vec` cleared
/// per execution, so a warm execution allocates nothing for it; a model tracks tens of runs,
/// where a binary search and a short move beat a tree's nodes.
#[derive(Default)]
pub(crate) struct ByteMap {
    spans: Vec<Span>,
    /// The gaps one read fills, reused.
    scratch: Vec<(usize, usize)>,
}

impl ByteMap {
    pub(crate) fn clear(&mut self) {
        self.spans.clear();
    }

    /// The runs that start in `start..end`, as a range of `spans`.
    fn range(&self, start: usize, end: usize) -> (usize, usize) {
        let from = self.spans.partition_point(|it| it.start < start);
        let to = self.spans.partition_point(|it| it.start < end);
        (from, to)
    }

    /// Makes `at` a boundary between runs, if a run covers it.
    fn split(&mut self, at: usize) {
        let after = self.spans.partition_point(|it| it.start < at);
        let Some(before) = after.checked_sub(1) else { return };
        let Some(span) = self.spans.get_mut(before) else { return };
        if span.end <= at {
            return;
        }
        // clone: a split run's right half, a plain copy of its shadow
        let mut right = span.clone();
        span.end = at;
        right.start = at;
        self.spans.insert(after, right);
    }

    /// Puts one run over `start..end`, whose edges are boundaries.
    fn replace(&mut self, start: usize, end: usize, span: Span) -> Result<(), String> {
        if span.start != start || span.end != end {
            return Err(String::from("invalid byte replacement"));
        }
        let (from, to) = self.range(start, end);
        if from == to {
            self.spans.insert(from, span);
        } else {
            *self.spans.get_mut(from).ok_or("invalid byte replacement index")? = span;
            self.spans.drain(from + 1..to);
        }
        Ok(())
    }

    /// Records a read by `thread` over `start..end`, whose edges are boundaries: never-written
    /// gaps get runs of their own first (an initial value happens before everything).
    fn fill(&mut self, start: usize, end: usize, thread: Tid, clock: &Clock, at: At) -> Result<(), String> {
        self.scratch.clear();
        let (from, to) = self.range(start, end);
        let mut cursor = start;
        for span in self.spans.get(from..to).ok_or("invalid gap scan range")? {
            if span.start > cursor {
                self.scratch.push((cursor, span.start));
            }
            cursor = span.end;
        }
        if cursor < end {
            self.scratch.push((cursor, end));
        }
        for &(gap, gap_end) in &self.scratch {
            let index = self.spans.partition_point(|it| it.start < gap);
            self.spans.insert(
                index,
                Span { start: gap, end: gap_end, shadow: Cell::new(), freed: false },
            );
        }
        let (from, to) = self.range(start, end);
        for span in self.spans.get_mut(from..to).ok_or("invalid shadow range")? {
            span.shadow.reads.set(thread, clock.get(thread));
            *span.shadow.reads_at.get_mut(thread).ok_or("invalid shadow lane")? = Some(at);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use core::panic::Location;

    use super::Bytes;
    use crate::{
        clock::Stamp,
        path::{Mode, Path},
        rng::Rng,
        rt::Runtime,
    };

    /// The runs against a shadow per byte (its last write, and thread 0's last read), over
    /// seeded writes and reads of a 64-byte buffer.
    #[test]
    fn the_byte_map_keeps_what_a_shadow_per_byte_keeps() {
        const BASE: usize = 0x1000;
        for seed in 0..32 {
            let mut rt = Runtime::new(Path::new(Mode::Explore, None, 100), 1);
            rt.begin();
            let mut rng = Rng::new(seed);
            let mut bytes: [Option<(Stamp, u32)>; 64] = [None; 64];
            for _ in 0..200 {
                let start = rng.index(64);
                let end = start + 1 + rng.index(64 - start);
                let write = rng.coin();
                let kind = if write { Bytes::Write } else { Bytes::Read };
                assert!(
                    rt.bytes_access(BASE + start, end - start, Location::caller(), kind).is_ok()
                );
                let now = rt.threads[0].clock.get(0);
                for byte in &mut bytes[start..end] {
                    *byte = match (write, *byte) {
                        (true, _) => Some((Stamp { thread: 0, at: now }, 0)),
                        (false, None) => Some((Stamp::INIT, now)),
                        (false, Some((wrote, _))) => Some((wrote, now)),
                    };
                }
                let spans = &rt.bytes.spans;
                assert!(spans.iter().all(|it| it.start < it.end));
                assert!(spans.windows(2).all(|it| it[0].end <= it[1].start), "runs overlap");
                for (at, &byte) in bytes.iter().enumerate() {
                    let span = spans.iter().find(|it| it.start <= BASE + at && BASE + at < it.end);
                    let kept = span.map(|it| (it.shadow.write, it.shadow.reads.get(0)));
                    assert_eq!(kept, byte, "byte {at} after seed {seed}");
                }
            }
        }
    }
}
