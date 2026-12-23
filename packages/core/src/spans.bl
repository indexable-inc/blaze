//! Memory an asker owns that effects read into and write from: [`crate::Effect::ReadInto`] and
//! [`crate::Effect::WriteFrom`].
//!
//! An asker registers a region of its memory once ([`Spans::register`]), and names a part of it
//! in an effect as a [`Span`]: data, not a pointer, so an [`crate::Effect`] stays `Clone + Eq +
//! Debug`, a test can log it, and [`crate::sim::Sim`] carries it out against the same memory a
//! real driver would. A driver turns a span into an address as it starts the effect, checking that
//! its region is registered (a stale one, unregistered since, is refused by its generation) and
//! that the span lies inside it.
//!
//! The registry is the process's: a table of slots, each a state word (its generation, and
//! whether it is free, being filled or live) beside the region's base and length, so a lookup
//! is a few atomic loads and a compare, and no lock is taken on the IO path. The table grows:
//! it is chunks of [`CHUNK`] slots, the first static and each later one made the first time a
//! registration finds every slot before it taken, published with one compare-and-swap and never
//! freed or moved, so a slot's address is good for the process's life. It holds up to
//! [`REGIONS`] regions at once (a test binary holds a pool a store, hundreds at a time).
//!
//! The asker's contract, turned around from [`crate::Effect::Map`]'s: while a read into a span is
//! in flight, nothing reads, writes or gives back the span's bytes (they are the kernel's; after it
//! completes or fails they are the asker's again, holding what the completion says); while a write
//! from a span is in flight, nothing writes or gives back its bytes. The store's pool upholds it
//! with its pages' `Loading` state and its commit's pins. [`Spans::register`] is `unsafe`
//! because a driver writes into the memory through the address it was given, which the borrow
//! checker cannot see.
//!
//! Why unsafe here: a registered region is memory of the asker's that the drivers write into and
//! read from by address, outside any borrow. This module is the one place a span becomes an
//! address or a slice; the threads driver and the simulation reach the bytes through its safe
//! [`Resolved::with`] and [`Resolved::with_mut`], whose soundness is the registrant's promise.

use std::{
    alloc::{Layout, alloc_zeroed, dealloc},
    fmt,
    ptr::NonNull,
    sync::atomic::{AtomicPtr, AtomicU64, AtomicUsize, Ordering},
};

use blaze_own::{Alloc, LenIdx as _, cap};

use crate::{Cache, FileName, IoError};

/// Slots of one chunk of the registry's table.
const CHUNK: usize = 64;

/// Chunks the table grows to.
const CHUNKS: usize = 1024;

/// The most regions registered at once: a store's pool registers one, and a test binary holds
/// hundreds of stores. The table grows to this a chunk at a time.
pub const REGIONS: usize = CHUNK * CHUNKS;

/// What a read or write that bypasses the page cache ([`Cache::Bypassed`]) must be a whole
/// number of: its file offset, its span's address and its span's length. 4 KiB: every NVMe
/// drive's logical block, Linux's `O_DIRECT` alignment on the file systems blaze runs on, and
/// NTFS's `FILE_FLAG_NO_BUFFERING` sector multiple. Asked of every driver, the simulation too,
/// so a misaligned asker fails in its tests as it would on Linux.
pub const DIRECT_ALIGN: u64 = 4096;

/// A region of memory registered with [`Spans::register`]: which slot of the table, and which of
/// the slot's registrations. Only its [`Registered`] guard makes one, so only the registrant can
/// hand out spans of its memory.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct SpanRegion {
    slot: u32,
    generation: u32,
}

/// `len` bytes at `offset` of a registered region, which a read fills or a write takes its bytes
/// from.
#[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug)]
pub struct Span {
    pub region: SpanRegion,
    pub offset: u64,
    pub len: u32,
}

impl Span {
    /// The offset one past its last byte, saturated for malformed spans so even
    /// a refusal can display them. No registered allocation reaches u64::MAX.
    pub fn end(&self) -> u64 {
        self.offset.saturating_add(u64::from(self.len))
    }
}

impl fmt::Display for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}..{} of {}", self.offset, self.end(), name_of(self.region))
    }
}

/// Free: no region; [`Spans::register`] may take it.
const FREE: u64 = 0;
/// Taken by a registration still writing its base, length and name.
const FILLING: u64 = 1;
/// A region's, looked up by spans.
const LIVE: u64 = 2;
/// No more generations. Reusing generation zero could revive a stale span.
const RETIRED: u64 = 3;
const PHASE: u64 = 3;

/// One slot of the table: the state word (generation above the two bits of [`FREE`],
/// [`FILLING`], [`LIVE`] or [`RETIRED`]), and the region's base, length and name, written while the slot is
/// [`FILLING`] and read only once its state is seen [`LIVE`] with an acquire load.
struct Slot {
    state: AtomicU64,
    base: AtomicPtr<u8>,
    len: AtomicUsize,
    name: AtomicPtr<u8>,
    name_len: AtomicUsize,
}

impl Slot {
    const EMPTY: Slot = Slot {
        state: AtomicU64::new(FREE),
        base: AtomicPtr::new(core::ptr::null_mut()),
        len: AtomicUsize::new(0),
        name: AtomicPtr::new(core::ptr::null_mut()),
        name_len: AtomicUsize::new(0),
    };

    fn release(&self, generation: u32) {
        let next = match generation.checked_add(1) {
            Some(next) => u64::from(next) << 2 | FREE,
            None => RETIRED,
        };
        self.state.store(next, Ordering::Release);
    }

    /// The first load sees publication. If any payload load instead reads a
    /// later registration's store, the paired fences order its FILLING before
    /// our second state load. That load cannot still see the old generation.
    fn snapshot<T>(&self, generation: u32, read: impl FnOnce() -> T) -> Option<T> {
        let expected = live(generation);
        if self.state.load(Ordering::Acquire) != expected {
            return None;
        }
        let value = read();
        core::sync::atomic::fence(Ordering::Acquire);
        (self.state.load(Ordering::Relaxed) == expected).then_some(value)
    }
}

/// The table's first chunk: enough for a daemon, with nothing allocated.
static FIRST: [Slot; CHUNK] = [const { Slot::EMPTY }; CHUNK];

/// The table's later chunks, by number (the first's place is unused): null until made.
static LATER: [AtomicPtr<[Slot; CHUNK]>; CHUNKS] =
    [const { AtomicPtr::new(core::ptr::null_mut()) }; CHUNKS];

/// Chunk `n` of the table, if it is made.
fn chunk(n: usize) -> Option<&'static [Slot; CHUNK]> {
    if n == 0 {
        return Some(&FIRST);
    }
    let made = LATER.get(n)?.load(Ordering::Acquire);
    // SAFETY: a pointer that is not null was published by `grow` with a release
    // compare-and-swap, of a chunk it leaked whole and that nothing frees or moves.
    (!made.is_null()).then(|| unsafe { &*made })
}

/// Chunk `n` (not the first, and inside the table) made, or the one another thread made first.
/// The slow path of a registration, once a chunk: one allocation, published by one
/// compare-and-swap, so no lock is taken and a lookup never waits.
fn grow(n: usize) -> Option<&'static [Slot; CHUNK]> {
    let target = LATER.get(n)?;
    // alloc: a chunk of the registry, once per `CHUNK` regions held at once, kept for the process's life
    let fresh = Box::into_raw(Box::new([const { Slot::EMPTY }; CHUNK]));
    let made = match target.compare_exchange(
        core::ptr::null_mut(),
        fresh,
        Ordering::AcqRel,
        Ordering::Acquire,
    ) {
        Ok(_) => fresh,
        Err(theirs) => {
            // SAFETY: `fresh` is this call's own box, which no one else was given.
            drop(unsafe { Box::from_raw(fresh) });
            theirs
        }
    };
    // SAFETY: published (by this call or another's) and never freed or moved.
    Some(unsafe { &*made })
}

/// The slot numbered `at`, if its chunk is made.
fn slot_at(at: u32) -> Option<&'static Slot> {
    let at = at.to_usize();
    chunk(at / CHUNK)?.get(at % CHUNK)
}

fn live(generation: u32) -> u64 {
    u64::from(generation) << 2 | LIVE
}

/// The registry of regions effects may read into and write from.
pub struct Spans;

/// No capacity for a region, in the registry or in the backing allocation.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SpansFull {
    pub name: &'static str,
}

impl fmt::Display for SpansFull {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "registering {} for reads into and writes from it: cannot allocate memory or \
             obtain a slot in the registry of {REGIONS} regions (blaze_core::spans::REGIONS)",
            self.name
        )
    }
}

impl core::error::Error for SpansFull {}

impl Spans {
    /// `len` bytes at `base`, named `name` in every error about them, registered for
    /// [`crate::Effect::ReadInto`] and [`crate::Effect::WriteFrom`] until the guard is dropped.
    ///
    /// # Safety
    ///
    /// The bytes `base..base + len` are within one allocation, initialized, readable and writable,
    /// and stay so until the guard is dropped. The caller hands the guard's spans only to effects that keep the
    /// contract of the module's docs (nothing touches a read's span while it is in flight, nothing
    /// writes a write's span while it is in flight), and drops the guard only once no effect on a
    /// span of it is in flight. This includes direct calls to [`read_into`] and [`written_from`].
    /// Dropping the guard must happen before any later use of stale spans for IO. A driver
    /// writes into the bytes from another thread (the threads driver, the kernel), so a read
    /// of them that races a read in flight is a data race.
    pub unsafe fn register(
        name: &'static str,
        base: NonNull<u8>,
        len: usize,
    ) -> Result<Registered, SpansFull> {
        // Bounded: each chunk of the table once, the first free slot taken; a chunk not yet
        // made is made, so only a table grown to its last chunk with every slot taken refuses.
        for n in 0..CHUNKS {
            let slots = match chunk(n) {
                Some(slots) => slots,
                None => grow(n).ok_or(SpansFull { name })?,
            };
            for (at, slot) in slots.iter().enumerate() {
                let state = slot.state.load(Ordering::Relaxed);
                if state & PHASE != FREE {
                    continue;
                }
                let generation = u32::try_from(state >> 2).map_err(|_| SpansFull { name })?;
                let index = u32::try_from(n * CHUNK + at).map_err(|_| SpansFull { name })?;
                let filling = u64::from(generation) << 2 | FILLING;
                if slot
                    .state
                    .compare_exchange(state, filling, Ordering::Acquire, Ordering::Relaxed)
                    .is_err()
                {
                    continue;
                }
                // Pair with Slot::snapshot if it sees even one of these stores.
                core::sync::atomic::fence(Ordering::Release);
                slot.base.store(base.as_ptr(), Ordering::Relaxed);
                slot.len.store(len, Ordering::Relaxed);
                slot.name.store(name.as_ptr().cast_mut(), Ordering::Relaxed);
                slot.name_len.store(name.len(), Ordering::Relaxed);
                slot.state.store(live(generation), Ordering::Release);
                let region = SpanRegion { slot: index, generation };
                return Ok(Registered { region, len, name });
            }
        }
        Err(SpansFull { name })
    }

    /// How many regions are registered now.
    pub fn registered() -> usize {
        (0..CHUNKS)
            .map_while(chunk)
            .flatten()
            .filter(|it| it.state.load(Ordering::Relaxed) & PHASE == LIVE)
            .count()
    }
}

/// A region registered by [`Spans::register`], unregistered when dropped: a span of it in an
/// effect asked after that fails, naming it.
#[derive(Debug)]
pub struct Registered {
    region: SpanRegion,
    len: usize,
    name: &'static str,
}

impl Registered {
    pub fn region(&self) -> SpanRegion {
        self.region
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn name(&self) -> &'static str {
        self.name
    }

    /// `len` bytes at `offset` of the region. Not checked here: a driver refuses a span past
    /// the region's end, naming it.
    pub fn span(&self, offset: u64, len: u32) -> Span {
        Span { region: self.region, offset, len }
    }
}

impl Drop for Registered {
    fn drop(&mut self) {
        if let Some(slot) = slot_at(self.region.slot) {
            slot.release(self.region.generation);
        }
    }
}

/// The name a region was registered under, or what it is when it is not registered now: for an
/// error.
fn name_of(region: SpanRegion) -> String {
    let Some(slot) = slot_at(region.slot) else {
        // alloc: an error path.
        return format!("region {} (no slot of the registry)", region.slot);
    };
    let Some((at, len)) = slot.snapshot(region.generation, || {
        (slot.name.load(Ordering::Relaxed), slot.name_len.load(Ordering::Relaxed))
    }) else {
        // alloc: an error path.
        return format!(
            "region {}.{} (not registered now: given back, or never registered)",
            region.slot, region.generation
        );
    };
    // SAFETY: `register` stored a `&'static str`'s address and length before it published the
    // slot live with a release store, which the acquire load above saw; a `'static` string lives
    // as long as the program and is UTF-8.
    let name = unsafe { core::str::from_utf8_unchecked(core::slice::from_raw_parts(at.cast_const(), len)) };
    // alloc: an error path.
    format!("{name} (region {})", region.slot)
}

/// A span as a driver reaches it: the address of its first byte and its length, checked to lie
/// inside its registered region.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Resolved {
    at: NonNull<u8>,
    len: usize,
}

// SAFETY: a resolved span is an address and a length the registrant promised are its memory's,
// read and written by whichever thread runs the effect (`Spans::register`'s contract).
unsafe impl Send for Resolved {}

impl Resolved {
    pub(crate) fn addr(&self) -> u64 {
        // io_uring also uses this integer as a buffer pointer in an SQE.
        crate::wide_len(self.at.as_ptr().expose_provenance())
    }

    pub(crate) fn len(&self) -> usize {
        self.len
    }

    /// `f` of the span's bytes, to write into: a read into it.
    pub(crate) fn with_mut<R>(&self, f: impl FnOnce(&mut [u8]) -> R) -> R {
        // SAFETY: `Spans::register`'s contract: the bytes are the registrant's, alive while it is
        // registered (checked as the span was resolved), and nothing else touches a read's span
        // while it is in flight, so this is the one reference to them for the call.
        f(unsafe { core::slice::from_raw_parts_mut(self.at.as_ptr(), self.len) })
    }

    /// `f` of the span's bytes, to read: a write from it.
    pub(crate) fn with<R>(&self, f: impl FnOnce(&[u8]) -> R) -> R {
        // SAFETY: as in `with_mut`: nothing writes a write's span while it is in flight.
        f(unsafe { core::slice::from_raw_parts(self.at.as_ptr(), self.len) })
    }
}

/// The spans of a run, at most [`crate::threads::RUN_MOST`], filled in order from `at` of
/// `file` by one `preadv` (more only where the system cuts one short before the file's end, or
/// `EINTR` interrupts it, at most [`crate::fs::INTERRUPTS`] times): how many bytes in all, fewer
/// only at the file's end. Bypassing the cache, a read that ends off [`DIRECT_ALIGN`] is the
/// file's end, as [`crate::fs::read_into`] takes it.
#[cfg(unix)]
pub(crate) fn read_run(
    file: &std::fs::File,
    at: u64,
    spans: impl Iterator<Item = Resolved>,
    cache: Cache,
) -> std::io::Result<usize> {
    use std::{io, os::fd::AsFd as _};
    const MOST: usize = crate::threads::RUN_MOST;
    let mut taken = [Resolved { at: NonNull::dangling(), len: 0 }; MOST];
    let mut count = 0;
    let too_many = || io::Error::new(io::ErrorKind::InvalidInput, "too many spans in a read run");
    for span in spans {
        *taken.get_mut(count).ok_or_else(too_many)? = span;
        count += 1;
    }
    // No two spans of the run overlap, or the slices below would alias: sorted by address, each
    // ends at or before the next starts. 64 at most, so the sort is on the stack and short.
    let mut sorted = taken;
    let sorted = sorted.get_mut(..count).ok_or_else(too_many)?;
    sorted.sort_unstable_by_key(|span| span.addr());
    for (first, second) in sorted.iter().zip(sorted.iter().skip(1)) {
        if second.addr() - first.addr() >= crate::wide_len(first.len) {
            continue;
        }
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            // alloc: an error path.
            format!(
                "two spans of one batched read overlap ({} bytes at {:#x} and {:#x}): a batch's \
                 parts read into distinct memory",
                first.len,
                first.addr(),
                second.addr()
            ),
        ));
    }
    let mut slices: [io::IoSliceMut<'_>; MOST] = core::array::from_fn(|_| io::IoSliceMut::new(&mut []));
    let mut want = 0usize;
    for (slice, span) in slices.iter_mut().zip(taken.iter().take(count)) {
        // SAFETY: as `Resolved::with_mut`: `Spans::register`'s contract makes the bytes the
        // registrant's, alive while it is registered (checked as the span was resolved), and
        // nothing else touches a read's span while it is in flight; no two spans of the run
        // overlap (checked above), so no two slices alias. The slices live only for this call.
        *slice = io::IoSliceMut::new(unsafe { core::slice::from_raw_parts_mut(span.at.as_ptr(), span.len) });
        want = want.checked_add(span.len).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidInput, "read run length exceeds usize")
        })?;
    }
    if !crate::valid_positional_span(at, want) {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "read run exceeds i64::MAX"));
    }
    let mut left: &mut [io::IoSliceMut<'_>] = slices.get_mut(..count).ok_or_else(too_many)?;
    let (mut read, mut interrupted) = (0, 0);
    while read < want {
        match crate::raw::preadv(file.as_fd(), left, at + crate::wide_len(read)) {
            Ok(0) => break,
            Ok(n) if n > want - read => {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "preadv exceeded the read run"));
            }
            Ok(n) => {
                read += n;
                if cache == Cache::Bypassed && crate::wide_len(read) % DIRECT_ALIGN != 0 {
                    break;
                }
                io::IoSliceMut::advance_slices(&mut left, n);
            }
            Err(error)
                if error.kind() == io::ErrorKind::Interrupted && interrupted < crate::fs::INTERRUPTS =>
            {
                interrupted += 1;
            }
            Err(error) => return Err(error),
        }
    }
    Ok(read)
}

/// `span` of the effect `what` of `file` at `at`, through `cache`, as a driver reaches it, or
/// why it is refused: the file range out of bounds, its region not registered now,
/// the span past the region's end, or, to
/// bypass the page cache, an offset, address or length that is not a whole number of
/// [`DIRECT_ALIGN`]. Every driver asks this before anything else, so each refuses the same.
pub(crate) fn resolve(
    span: &Span,
    file: &FileName,
    at: u64,
    cache: Cache,
    what: &str,
) -> Result<Resolved, IoError> {
    if !crate::valid_positional_span(at, span.len.to_usize()) {
        return Err(refusal(span, file, at, what, format_args!("file range exceeds i64::MAX")));
    }
    let Some(slot) = slot_at(span.region.slot) else {
        return Err(refusal(span, file, at, what, format_args!("no such region")));
    };
    // A snapshot validates the pair. The registration contract keeps the
    // allocation alive for the entire effect after the lookup.
    let Some((base, len)) = slot.snapshot(span.region.generation, || {
        (slot.base.load(Ordering::Relaxed), slot.len.load(Ordering::Relaxed))
    }) else {
        return Err(refusal(span, file, at, what, format_args!("its region is not registered")));
    };
    let len = crate::wide_len(len);
    if span.offset > len || u64::from(span.len) > len - span.offset {
        return Err(refusal(span, file, at, what, format_args!("past the region's end at {len}")));
    }
    if span.len == 0 {
        return Err(refusal(span, file, at, what, format_args!("an empty span")));
    }
    let offset = usize::try_from(span.offset)
        .map_err(|_| refusal(span, file, at, what, format_args!("offset exceeds usize")))?;
    let start = base.addr().checked_add(offset)
        .ok_or_else(|| refusal(span, file, at, what, format_args!("address overflow")))?;
    if cache == Cache::Bypassed {
        let align = DIRECT_ALIGN;
        if at % align != 0 || crate::wide_len(start) % align != 0 || u64::from(span.len) % align != 0 {
            return Err(refusal(span, file, at, what, format_args!(
                "bypassing the page cache takes an offset, address and length that are each a \
                 whole number of {align} bytes (blaze_core::spans::DIRECT_ALIGN); nothing goes \
                 through the cache instead"
            )));
        }
    }
    match NonNull::new(base.with_addr(start)) {
        Some(at) => Ok(Resolved { at, len: span.len.to_usize() }),
        None => Err(refusal(span, file, at, what, format_args!("a region at address 0"))),
    }
}

/// A read into `span` carried out by a driver outside this crate (a model's file system, which
/// holds its files' bytes itself): `bytes`, what the file holds from `at` on, copied into the
/// span's first bytes, as many as fit, and how many that was. The span's bytes past them are
/// left as they were. Refused as every driver refuses a span ([`resolve`]).
pub fn read_into(
    span: &Span,
    file: &FileName,
    at: u64,
    cache: Cache,
    bytes: &[u8],
) -> Result<u32, IoError> {
    let resolved = resolve(span, file, at, cache, "reading")?;
    resolved.with_mut(|into| {
        let len = into.len().min(bytes.len());
        let invalid = || refusal(span, file, at, "reading", format_args!("invalid read length {len}"));
        let count = u32::try_from(len).map_err(|_| invalid())?;
        let target = into.get_mut(..len).ok_or_else(invalid)?;
        target.copy_from_slice(bytes.get(..len).ok_or_else(invalid)?);
        Ok(count)
    })
}

/// A write from `span` carried out by a driver outside this crate: the span's bytes as they
/// are now, copied, for the driver to put at `at` of `file`. Refused as every driver refuses a
/// span ([`resolve`]).
pub fn written_from(
    span: &Span,
    file: &FileName,
    at: u64,
    cache: Cache,
) -> Result<cap::Vec<u8>, IoError>
using alloc: Alloc<'_>
{
    let resolved = resolve(span, file, at, cache, "writing")?;
    // alloc: a model's driver keeps the bytes as its file's change; never a build's path.
    resolved.with(|bytes| with alloc = alloc { cap::Vec::try_from_slice(bytes) })
        .map_err(|why| refusal(span, file, at, "writing", format_args!("copying span: {why:?}")))
}

/// Why [`resolve`] refused `span` of the effect `what` of `file` at `at`.
fn refusal(span: &Span, file: &FileName, at: u64, what: &str, why: fmt::Arguments<'_>) -> IoError {
    // alloc: an error path.
    IoError(format!("{what} {file} at {at}, span {span}: {why}"))
}

/// Memory of its own, zeroed and aligned to [`DIRECT_ALIGN`], registered for reads into and
/// writes from it: what a test or a simulation hands [`crate::Effect::ReadInto`] and
/// [`crate::Effect::WriteFrom`]. The store's pool registers its own reserved region instead.
///
/// Its bytes are reached by copies only ([`Memory::read`], [`Memory::write`], [`Memory::fill`]),
/// each a borrow that ends with the call, never a reference held while a driver writes.
pub struct Memory {
    // Fields drop in declaration order. Unregister before returning the bytes.
    registered: Registered,
    allocation: Allocation,
}

struct Allocation {
    at: NonNull<u8>,
    layout: Layout,
}

impl Memory {
    /// `len` bytes (at least one), zeroed, registered as `name`.
    ///
    /// # Safety
    ///
    /// [`Spans::register`]'s contract for every effect asked on its spans: none of [`Memory`]'s
    /// methods is called on bytes of a span while a read into it is in flight, nor
    /// [`Memory::write`] or [`Memory::fill`] on bytes of a span while a write from it is. Under
    /// [`crate::sim::Sim`], which touches the memory only inside its `poll` and `crash` on the
    /// calling thread, no call is a data race; one that breaks the contract reads what the
    /// simulation scribbled, which is what a test of the asker's contract looks for.
    pub unsafe fn new(name: &'static str, len: usize) -> Result<Memory, SpansFull> {
        let align = usize::try_from(DIRECT_ALIGN).map_err(|_| SpansFull { name })?;
        let layout = Layout::from_size_align(len.max(1), align).map_err(|_| SpansFull { name })?;
        // SAFETY: the layout's size is at least one byte (`layout`).
        // alloc: a test's or a simulation's memory, once per region.
        let at = NonNull::new(unsafe { alloc_zeroed(layout) })
            .ok_or(SpansFull { name })?;
        let allocation = Allocation { at, layout };
        // SAFETY: the bytes were just allocated, are this `Memory`'s until it drops, and it drops
        // the registration before it frees them; the caller keeps the contract above.
        let registered = unsafe { Spans::register(name, at, len) }?;
        Ok(Memory { registered, allocation })
    }

    pub fn len(&self) -> usize {
        self.registered.len()
    }

    pub fn is_empty(&self) -> bool {
        self.registered.is_empty()
    }

    pub fn region(&self) -> SpanRegion {
        self.registered.region()
    }

    /// `len` bytes at `offset`.
    pub fn span(&self, offset: u64, len: u32) -> Span {
        Span { region: self.region(), offset, len }
    }

    fn contains(&self, offset: usize, len: usize) -> bool {
        offset <= self.len() && len <= self.len() - offset
    }

    /// Copy into `into`, refusing a range outside this memory before touching either buffer.
    pub fn read(&self, offset: usize, into: &mut [u8]) -> Result<(), IoError> {
        if !self.contains(offset, into.len()) {
            return Err(IoError(format!("read {} bytes at {offset} outside {self:?}", into.len())));
        }
        // SAFETY: inside the allocation (checked), and by `Memory::new`'s contract no driver
        // writes these bytes during the call; the slice ends with it.
        let bytes = unsafe { core::slice::from_raw_parts(self.allocation.at.as_ptr().add(offset), into.len()) };
        into.copy_from_slice(bytes);
        Ok(())
    }

    /// Copy `bytes` at `offset`, refusing a range outside this memory before writing.
    pub fn write(&mut self, offset: usize, bytes: &[u8]) -> Result<(), IoError> {
        if !self.contains(offset, bytes.len()) {
            return Err(IoError(format!("write {} bytes at {offset} outside {self:?}", bytes.len())));
        }
        // SAFETY: as in `read`, and `&mut self` is the one borrow of the memory here.
        let into =
            unsafe { core::slice::from_raw_parts_mut(self.allocation.at.as_ptr().add(offset), bytes.len()) };
        into.copy_from_slice(bytes);
        Ok(())
    }

    /// `len` bytes at `offset` set to `byte`: memory given back to the system and not to be read
    /// (the pool's DST poisons evicted pages with `0xDB`). Refuses a range outside this memory.
    pub fn fill(&mut self, offset: usize, len: usize, byte: u8) -> Result<(), IoError> {
        if !self.contains(offset, len) {
            return Err(IoError(format!("fill {len} bytes at {offset} outside {self:?}")));
        }
        // SAFETY: as in `write`.
        let into = unsafe { core::slice::from_raw_parts_mut(self.allocation.at.as_ptr().add(offset), len) };
        into.fill(byte);
        Ok(())
    }
}

impl Drop for Allocation {
    fn drop(&mut self) {
        // SAFETY: allocated in `new` with this layout, and no longer registered.
        unsafe { dealloc(self.at.as_ptr(), self.layout) };
    }
}

impl fmt::Debug for Memory {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Memory({} bytes, {:?})", self.len(), self.registered)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        CHUNK, Cache, DIRECT_ALIGN, FileName, Memory, Ordering, PHASE, RETIRED, Slot, Span, Spans,
        live, resolve, written_from,
    };

    fn name(it: &str) -> FileName {
        crate::some(FileName::new(it))
    }

    #[test]
    fn positional_ranges_include_the_exclusive_end() {
        let max = crate::ok(u64::try_from(i64::MAX));
        assert!(crate::valid_positional_span(max, 0));
        assert!(crate::valid_positional_span(max - 1, 1));
        assert!(!crate::valid_positional_span(max, 1));
        assert!(!crate::valid_positional_span(u64::MAX, 0));
        assert!(!crate::valid_positional_span(u64::MAX, 1));
        assert!(!crate::valid_write_many(max - 1, &[vec![1], vec![2]]));
    }

    #[test]
    fn reuse_during_a_snapshot_discards_the_pair() {
        let slot = Slot::EMPTY;
        let generation = u32::MAX - 1;
        slot.state.store(live(generation), Ordering::Release);
        let pair = slot.snapshot(generation, || {
            let first = slot.name.load(Ordering::Relaxed);
            slot.release(generation);
            slot.state.store(live(u32::MAX), Ordering::Release);
            (first, slot.name_len.load(Ordering::Relaxed))
        });
        assert_eq!(pair, None);
        slot.release(u32::MAX);
        assert_eq!(slot.state.load(Ordering::Acquire) & PHASE, RETIRED);
        assert_eq!(slot.snapshot(0, || 1), None);
    }

    #[test]
    fn wrapping_byte_ranges_are_refused_before_pointer_arithmetic() {
        use blaze_own::{DropWith, testing::heap};

        // SAFETY: no effect touches the memory.
        let mut memory = crate::ok(unsafe { Memory::new("small", 8) });
        let span = memory.span(u64::MAX, 2);
        let why = resolve(&span, &name("pool/file"), 0, Cache::Kept, "read").unwrap_err();
        assert!(why.0.contains("past the region's end"), "{why}");
        let mut into = [1; 2];
        assert!(memory.read(usize::MAX, &mut into).is_err());
        assert_eq!(into, [1; 2]);
        assert!(memory.write(7, &into).is_err());
        assert!(memory.fill(2, usize::MAX, 1).is_err());
        crate::ok(memory.fill(8, 0, 1));
        crate::ok(memory.read(6, &mut into));
        assert_eq!(into, [0; 2]);
        crate::ok(memory.write(6, &[3, 4]));
        let alloc = heap().alloc();
        let copied = with alloc = alloc {
            crate::ok(written_from(&memory.span(6, 2), &name("pool/file"), 0, Cache::Kept))
        };
        let actual = <[u8; 2]>::try_from(copied.as_slice());
        copied.drop_with(alloc);
        assert_eq!(crate::ok(actual), [3, 4]);
    }

    /// A span resolves only while its region is registered and only inside it; one given back
    /// is refused by its generation even once its slot holds another region; bypassing the cache
    /// takes whole blocks of offset, address and length.
    #[test]
    fn a_span_resolves_only_inside_a_live_region() {
        let file = name("pool/pack-1");
        let block = crate::ok(usize::try_from(DIRECT_ALIGN));
        let len = crate::ok(u32::try_from(DIRECT_ALIGN));
        // SAFETY: no effect is asked on its spans.
        let memory = crate::ok(unsafe { Memory::new("test memory", 3 * block) });
        let span = memory.span(DIRECT_ALIGN, len);
        let resolved = crate::ok(resolve(&span, &file, 0, Cache::Kept, "read into"));
        assert_eq!(resolved.len(), block);
        assert!(resolve(&span, &file, 0, Cache::Bypassed, "read into").is_ok());
        let odd = memory.span(1, len);
        assert!(resolve(&odd, &file, 0, Cache::Kept, "read into").is_ok());
        let why = resolve(&odd, &file, 0, Cache::Bypassed, "read into").unwrap_err();
        assert!(why.0.contains("DIRECT_ALIGN") && why.0.contains("pool/pack-1"), "{why}");
        assert!(resolve(&span, &file, 1, Cache::Bypassed, "read into").is_err());
        let past = memory.span(2 * DIRECT_ALIGN, len + 1);
        let why = resolve(&past, &file, 0, Cache::Kept, "read into").unwrap_err();
        assert!(why.0.contains("past the region's end") && why.0.contains("test memory"), "{why}");
        drop(memory);
        let why = resolve(&span, &file, 0, Cache::Kept, "read into").unwrap_err();
        assert!(why.0.contains("not registered"), "{why}");
        // SAFETY: as above.
        let again = crate::ok(unsafe { Memory::new("another", block * 4) });
        assert!(resolve(&span, &file, 0, Cache::Kept, "read into").is_err());
        drop(again);
    }

    /// A slot given back is taken again, so registering and dropping more regions than the
    /// table has slots never fills it.
    #[test]
    fn regions_given_back_free_their_slots() {
        for _ in 0..3 * CHUNK {
            // SAFETY: no effect is asked on its spans.
            let memory = crate::ok(unsafe { Memory::new("churn", 16) });
            drop(memory);
        }
    }

    /// The table grows: 200 regions held at once (a test binary's stores, each with a pool)
    /// all register, past the first chunk's slots, each resolves to its own memory, and one
    /// given back is refused while the rest still resolve.
    #[test]
    fn two_hundred_regions_register_at_once() {
        let file = name("pool/pack-1");
        let block = crate::ok(usize::try_from(DIRECT_ALIGN));
        let len = crate::ok(u32::try_from(DIRECT_ALIGN));
        // SAFETY: no effect is asked on their spans.
        let held: Vec<Memory> =
            (0..200).map(|_| crate::ok(unsafe { Memory::new("one of many", block) })).collect();
        assert!(Spans::registered() >= 200);
        assert!(held.iter().any(|it| crate::ok(usize::try_from(it.region().slot)) >= CHUNK), "none past a chunk");
        let spans: Vec<Span> = held.iter().map(|it| it.span(0, len)).collect();
        let mut addrs: Vec<u64> = spans
            .iter()
            .map(|span| crate::ok(resolve(span, &file, 0, Cache::Kept, "read into")).addr())
            .collect();
        addrs.sort_unstable();
        addrs.dedup();
        assert_eq!(addrs.len(), 200, "each region resolves to memory of its own");
        let mut held = held;
        drop(held.pop());
        let why = resolve(&spans[199], &file, 0, Cache::Kept, "read into").unwrap_err();
        assert!(why.0.contains("not registered"), "{why}");
        assert!(resolve(&spans[0], &file, 0, Cache::Kept, "read into").is_ok());
    }
}
