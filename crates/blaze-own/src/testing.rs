//! Allocation-failure and leak testing, after Zig's `std.testing.allocator`, `FailingAllocator`
//! and `checkAllAllocationFailures` (the `testing` feature; `no_std`, no allocation of its own).
//!
//! - [`Counting`] wraps an allocator and keeps every live block: its sequence number, size and
//!   alignment. [`Counting::check`] says what is still live (a leak) and what was freed wrong (a
//!   double free, a free with another layout); fresh blocks, and the new bytes of a grown one,
//!   are filled with [`POISON`], so a read of a slot never written reads defined, recognizable
//!   bytes. Growth and shrinking are passed to the inner allocator, so one that resizes in
//!   place (an [`Inline`](crate::Inline) buffer's newest block) still does.
//! - [`FailAt`] wraps an allocator and refuses its `n`-th allocation or growth (one refusal).
//! - [`every_failure`] runs a closure once to count its allocations and growths, then once per
//!   one of them with that one refused, and requires every run to come back with the closure's
//!   typed error and to leave nothing live. A panic fails the test that called it, and an abort
//!   ends it: both are findings, as the rule for library code is a typed error. Under Miri it
//!   refuses [`MIRI_FAILURE_POINTS`] of them, spread evenly over the run.
//!
//! The table of live blocks has [`SLOTS`] entries (rule 18, a table a cap): an allocation past
//! it is refused and recorded as wrong, never untracked.
//!
//! How blaze-own's own methods fail, which these tests hold it to: every `try_` method returns
//! an [`AllocFailure`](crate::AllocFailure) (or a [`Refused`](crate::Refused) carrying the
//! value back) and leaves the value as it was. The methods without `try_` (`push`, `reserve`,
//! `new_in` of a box or counted value, `insert`, `extend`, `clone`, ...) call `error::fail`,
//! which panics with the `AllocFailure`: a panic, not an abort, so it fails one job (rule 20).
//! Only a reference count about to pass `isize::MAX` aborts. So library code uses the `try_`
//! forms, and only a binary's top decides that a refusal stops the process.

use core::{
    alloc::{AllocError, Allocator, Layout},
    fmt,
    ptr::NonNull,
    sync::atomic::{
        AtomicU8, AtomicUsize,
        Ordering::{AcqRel, Acquire, Relaxed, Release},
    },
};

/// A test's root allocator capability: the process's [`Heap`](crate::Heap), for a test, which
/// is its own entry (decision D102). The one constructor of a heap for tests, so the only name
/// a test uses: `blaze_own::testing::heap().alloc()` where code took `Alloc::global()`, and
/// `blaze_own::testing::heap().shared()` where it took `SharedAlloc::global()`; a crate turns
/// it on in its dev-dependencies (`blaze-own = { workspace = true, features = ["testing"] }`).
/// A use outside test code is a bug: the ratchet (tools/ratchets/alloc-global.txt) counts it
/// as an ambient allocator, as it counts `Alloc::global()`; non-test code takes `&Heap` or an
/// `Alloc<'_>` from its caller, up to the program's entry ([`Heap::process`](crate::Heap::process)).
pub fn heap() -> &'static crate::Heap {
    crate::Heap::for_tests()
}

/// The test heap as an allocator TYPE that is `Default`: for a test that must name an
/// allocator through a bound that defaults it (blaze-hash's `Default` and `FromIterator` for its
/// maps and sets, `A: Allocator + Default`; a `mem::take` of a struct holding one). Zero bytes;
/// every call goes to [`heap`]'s shared handle, so a block made through it may be freed through
/// any handle of the process heap and the other way round. In this module only (the `testing`
/// feature): shipped code never names an allocator it was not handed, so it never defaults one
/// (D170 C1); it takes `A` and calls `new_in(alloc)`.
#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct TestHeap;

// SAFETY: every method forwards, unchanged, to the process heap's shared handle, whose own
// contract (`SharedAlloc`'s `Allocator`) it is; every `TestHeap` is that one allocator.
unsafe impl Allocator for TestHeap {
    #[inline]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        heap().shared().allocate(layout)
    }

    #[inline]
    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        heap().shared().allocate_zeroed(layout)
    }

    /// # Safety
    /// Relinquish a live block from this allocator with a layout that fits it.
    #[inline]
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        // SAFETY: the caller's contract for `deallocate`, passed on; the block is the heap's.
        unsafe { heap().shared().deallocate(ptr, layout) }
    }

    /// # Safety
    /// Pass a live block from this allocator with a fitting old layout and a new size at least as large.
    #[inline]
    unsafe fn grow(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: the caller's contract for `grow`, passed on.
        unsafe { heap().shared().grow(ptr, old, new) }
    }

    /// # Safety
    /// Pass a live block from this allocator with a fitting old layout and a new size at least as large.
    #[inline]
    unsafe fn grow_zeroed(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: the caller's contract for `grow_zeroed`, passed on.
        unsafe { heap().shared().grow_zeroed(ptr, old, new) }
    }

    /// # Safety
    /// Pass a live block from this allocator with a fitting old layout and a new size no larger.
    #[inline]
    unsafe fn shrink(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: the caller's contract for `shrink`, passed on.
        unsafe { heap().shared().shrink(ptr, old, new) }
    }
}

// SAFETY: every `TestHeap` is the one process heap (above), so a copy frees what another made.
unsafe impl core::alloc::AllocatorClone for TestHeap {}

/// A process-lifetime bump allocator for `'static` test fixtures in crates that cannot depend
/// on `blaze-mem` or write `unsafe` (`#![forbid(unsafe_code)]`). Allocations live for the life
/// of the test process (`deallocate` is a no-op), satisfying [`BumpAlloc`](crate::BumpAlloc)
/// for `'static`. Available under the `testing` feature only; production code takes a
/// [`Bump`](crate::Bump) backed by a [`Frame`](../../blaze_mem) or arena.
struct TestBump;

// SAFETY: forwards allocations to the process test heap; `deallocate` is a no-op so blocks
// remain valid for `'static`.
unsafe impl Allocator for TestBump {
    #[inline]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        heap().shared().allocate(layout)
    }

    #[inline]
    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        heap().shared().allocate_zeroed(layout)
    }

    /// # Safety
    /// Relinquish a live block from this allocator with a layout that fits it.
    #[inline]
    unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {}
}

// SAFETY: `deallocate` is a no-op and `TEST_BUMP` lives for `'static`, so dropping a
// container allocated from `TestBump` without running `deallocate` leaves its bytes valid for
// `'static`.
unsafe impl crate::BumpAlloc for TestBump {}

/// A `'static` [`Bump`](crate::Bump) handle for test fixtures (under the `testing` feature).
pub fn bump() -> crate::Bump<'static> {
    static BUMP: crate::Erased<TestBump> = crate::Erased::new(TestBump);
    BUMP.bump()
}

/// A `'static` [`Arena`](crate::Arena) over [`bump`]: what a test of arena-lived code passes
/// (`UNMANAGED-RULES.md` section 3).
pub fn arena() -> crate::Arena<'static> {
    crate::Arena::of(bump())
}

/// Runs `body` with a fresh [`TestArena`], freed when `body` returns (or unwinds): what a test
/// of arena-lived code, and each case of a `blaze_sim::check`, takes instead of [`arena`],
/// whose blocks are never freed and add up over thousands of cases. Nothing `body` returns can
/// borrow the arena (`R` is chosen outside `'a`).
pub fn with_arena<R>(body: impl for<'a> FnOnce(crate::Arena<'a>) -> R) -> R {
    let arena = TestArena::new(TestArenaOpts { .. });
    body(arena.arena())
}

pub use crate::heap_arena::{HEAP_ARENA_CHUNKS as TEST_ARENA_CHUNKS, HeapArenaOpts as TestArenaOpts};

/// A test arena with an options-taking constructor.
#[repr(C)]
pub struct TestArena {
    header: crate::Header,
    inner: crate::heap_arena::HeapArena,
}

impl TestArena {
    /// An arena holding no chunk yet.
    pub fn new(opts: TestArenaOpts) -> Self {
        Self { header: crate::Header::of::<Self>(), inner: crate::heap_arena::HeapArena::with_opts(opts) }
    }

    pub fn arena(&self) -> crate::Arena<'_> {
        crate::Arena::of_frame(self)
    }

    pub fn used(&self) -> usize {
        self.inner.used()
    }

    pub fn held(&self) -> usize {
        self.inner.held()
    }

    pub fn reset(&mut self) {
        self.inner.reset();
    }
}

impl fmt::Debug for TestArena {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("TestArena").field("used", &self.used()).field("held", &self.held()).finish()
    }
}

// SAFETY: all blocks come from the inner arena and remain live until reset or drop.
unsafe impl Allocator for TestArena {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        self.inner.allocate(layout)
    }

    /// # Safety
    /// Relinquish a live block from this allocator with a layout that fits it.
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        // SAFETY: the block belongs to the inner arena and the caller supplies its layout.
        unsafe { self.inner.deallocate(ptr, layout) }
    }
}

// SAFETY: the first field of this repr(C) type is its own header, initialized in new.
unsafe impl crate::Headed for TestArena {}

// SAFETY: shared access delegates to HeapArena, whose blocks are reclaimed in bulk.
unsafe impl crate::BumpAlloc for TestArena {}

impl crate::ExtendTop for TestArena {
    /// # Safety
    /// As required by `ExtendTop`, exclusively own a live, nonempty bump block for the borrow.
    /// Keep its alignment and request at least its current size.
    unsafe fn extend_top(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> crate::Extension {
        // SAFETY: the caller supplies an exclusive live block and compatible layouts.
        // The inner arena also accepts blocks from other arenas under ExtendTop.
        unsafe { crate::ExtendTop::extend_top(&self.inner, ptr, old, new) }
    }
}

/// A bump arena over another one that counts the calls an arena container must never make:
/// `deallocate`, `grow` and `shrink` (none is passed on: a free is dropped, a resize is a fresh
/// block and a copy). To check point 1 of [`Arena`](crate::Arena)'s safety argument,
/// run an arena container over
/// `Arena::of_frame(&Erased::new(CountingBump::new(&inline)))` and asserts
/// [`CountingBump::assert_never_freed`]. Over an [`Inline`](crate::Inline) it also refuses when
/// the buffer is full, for the failure paths, and passes on the one resize an arena container
/// may ask for, growing the newest block in place ([`ExtendTop`](crate::ExtendTop)), counted in
/// [`CountingBump::extends`].
pub struct CountingBump<A> {
    inner: A,
    frees: AtomicUsize,
    grows: AtomicUsize,
    shrinks: AtomicUsize,
    extends: AtomicUsize,
}

impl<A> CountingBump<A> {
    /// Counts the calls made of `inner`, none yet.
    pub const fn new(inner: A) -> CountingBump<A> {
        CountingBump {
            inner,
            frees: AtomicUsize::new(0),
            grows: AtomicUsize::new(0),
            shrinks: AtomicUsize::new(0),
            extends: AtomicUsize::new(0),
        }
    }

    /// The blocks grown in place through [`ExtendTop`](crate::ExtendTop) (asked and granted).
    pub fn extends(&self) -> usize {
        self.extends.load(Relaxed)
    }

    /// The `deallocate` calls made.
    pub fn frees(&self) -> usize {
        self.frees.load(Relaxed)
    }

    /// The `grow` and `grow_zeroed` calls made.
    pub fn grows(&self) -> usize {
        self.grows.load(Relaxed)
    }

    /// The `shrink` calls made.
    pub fn shrinks(&self) -> usize {
        self.shrinks.load(Relaxed)
    }

    /// Panics, naming the count, unless no `deallocate`, `grow` or `shrink` was made.
    #[track_caller]
    pub fn assert_never_freed(&self) {
        let (frees, grows, shrinks) = (self.frees(), self.grows(), self.shrinks());
        assert!(
            frees == 0 && grows == 0 && shrinks == 0,
            "an arena container called the arena back: {frees} deallocate, {grows} grow, {shrinks} shrink"
        );
    }
}

impl<A> CountingBump<A> {
    /// A fresh block of `new` with the first `old.size()` bytes of `ptr`'s block: a resize
    /// without a free.
    ///
    /// # Safety
    ///
    /// `ptr` is a live block of `old` from this allocator and `new.size() >= copy`.
    unsafe fn moved(&self, ptr: NonNull<u8>, copy: usize, new: Layout) -> Result<NonNull<[u8]>, AllocError>
    where
        A: Allocator,
    {
        let block = self.inner.allocate(new)?;
        // SAFETY: the caller's contract: `copy` bytes of the old block are live, and the fresh
        // block has room for them and does not overlap a live block.
        unsafe { core::ptr::copy_nonoverlapping(ptr.as_ptr(), block.cast::<u8>().as_ptr(), copy) };
        Ok(block)
    }
}

// SAFETY: a block is the inner allocator's, handed out once and never given back (a free is
// counted and dropped), so blocks never overlap; a resize is a fresh block of the inner one
// with the bytes copied, the old block left as it was.
unsafe impl<A: Allocator> Allocator for CountingBump<A> {
    #[inline]
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        self.inner.allocate(layout)
    }

    /// # Safety
    /// Relinquish a live block from this allocator with a layout that fits it.
    #[inline]
    unsafe fn deallocate(&self, _ptr: NonNull<u8>, _layout: Layout) {
        self.frees.fetch_add(1, Relaxed);
    }

    /// # Safety
    /// Pass a live block from this allocator with a fitting old layout and a new size at least as large.
    unsafe fn grow(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        self.grows.fetch_add(1, Relaxed);
        // SAFETY: the caller's contract for `grow`: `new` is at least `old`.
        unsafe { self.moved(ptr, old.size(), new) }
    }

    /// # Safety
    /// Pass a live block from this allocator with a fitting old layout and a new size at least as large.
    unsafe fn grow_zeroed(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        self.grows.fetch_add(1, Relaxed);
        // SAFETY: as `grow`.
        let block = unsafe { self.moved(ptr, old.size(), new)? };
        // SAFETY: the bytes past `old.size()` are the fresh block's own.
        unsafe { block.cast::<u8>().as_ptr().add(old.size()).write_bytes(0, block.len() - old.size()) };
        Ok(block)
    }

    /// # Safety
    /// Pass a live block from this allocator with a fitting old layout and a new size no larger.
    unsafe fn shrink(&self, ptr: NonNull<u8>, _old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        self.shrinks.fetch_add(1, Relaxed);
        // SAFETY: the caller's contract for `shrink`: `new` is at most `old`, so its size of
        // bytes are live.
        unsafe { self.moved(ptr, new.size(), new) }
    }
}

// SAFETY: nothing is given back to the inner arena (above), so a block lives as long as the
// inner one keeps it: for a borrow of `self`, since `A: BumpAlloc` keeps it for the borrow of
// `A` that `self` holds or is. Holds for every lifetime in `A`.
unsafe impl<A: crate::BumpAlloc> crate::BumpAlloc for CountingBump<A> {}

// Sound under `min_specialization`: a concrete type (a generic `CountingBump<A: Allocator>`
// would add a bound the struct does not have). The one inner arena the tests count over.
impl<const BYTES: usize> crate::ExtendTop for CountingBump<&crate::Inline<BYTES>> {
    /// # Safety
    /// As required by `ExtendTop`, exclusively own a live, nonempty bump block for the borrow.
    /// Keep its alignment and request at least its current size.
    unsafe fn extend_top(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> crate::Extension {
        // SAFETY: the caller's contract, passed on.
        let grown = unsafe { crate::ExtendTop::extend_top(&self.inner, ptr, old, new) };
        if matches!(grown, Ok(Some(_))) {
            self.extends.fetch_add(1, Relaxed);
        }
        grown
    }
}

/// The byte a fresh block is filled with.
pub const POISON: u8 = 0xA5;

/// How many blocks a [`Counting`] can hold live at once.
pub const SLOTS: usize = 256;

/// A slot's address word: free, being filled, or a live block's address.
const FREE: usize = 0;
const CLAIMED: usize = 1;

/// One entry of the live-block table.
struct Slot {
    /// [`FREE`], [`CLAIMED`] (fields being written), or the block's address (fields readable,
    /// published by a release store).
    addr: AtomicUsize,
    size: AtomicUsize,
    align: AtomicUsize,
    seq: AtomicUsize,
}

impl Slot {
    const EMPTY: Slot = Slot {
        addr: AtomicUsize::new(FREE),
        size: AtomicUsize::new(0),
        align: AtomicUsize::new(0),
        seq: AtomicUsize::new(0),
    };
}

/// What a [`Counting`] saw done wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum Wrong {
    /// A free of a block not live: freed twice, or never this allocator's.
    NotLive = 1,
    /// A free (or a resize) with another layout than the block was made with.
    OtherLayout = 2,
    /// A request for zero bytes, which blaze-own never makes.
    ZeroSize = 3,
    /// More than [`SLOTS`] blocks live at once; the allocation was refused.
    TableFull = 4,
}

impl From<Wrong> for u8 {
    fn from(wrong: Wrong) -> Self {
        match wrong {
            Wrong::NotLive => 1,
            Wrong::OtherLayout => 2,
            Wrong::ZeroSize => 3,
            Wrong::TableFull => 4,
        }
    }
}

impl Wrong {
    fn from_code(code: u8) -> Option<Wrong> {
        match code {
            1 => Some(Wrong::NotLive),
            2 => Some(Wrong::OtherLayout),
            3 => Some(Wrong::ZeroSize),
            4 => Some(Wrong::TableFull),
            _ => None,
        }
    }
}

/// A block still live: its sequence number among the allocator's allocations (from 0), size
/// and alignment. No address: it differs between runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Block {
    pub seq: usize,
    pub size: usize,
    pub align: usize,
}

/// What [`Counting::check`] refused: blocks still live (the first few named) or something done
/// wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Leaked {
    pub live: usize,
    pub live_bytes: usize,
    /// The live blocks of lowest sequence number, up to four.
    pub first: [Option<Block>; 4],
    /// How many wrong things were seen (saturating at `usize::MAX`), and the first.
    pub wrong: usize,
    pub first_wrong: Option<Wrong>,
}

impl fmt::Display for Leaked {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(wrong) = self.first_wrong {
            write!(f, "{} wrong uses of the allocator, the first {wrong:?}", self.wrong)?;
            if self.live == 0 {
                return Ok(());
            }
            f.write_str("; ")?;
        }
        write!(f, "{} blocks ({} bytes) still live", self.live, self.live_bytes)?;
        for block in self.first.iter().flatten() {
            write!(f, ", allocation #{} of {} bytes aligned to {}", block.seq, block.size, block.align)?;
        }
        Ok(())
    }
}

/// An allocator over `A` that keeps every live block (see the module).
pub struct Counting<A: Allocator> {
    inner: A,
    slots: [Slot; SLOTS],
    /// Slots below this have been used; the rest are free. Scans stop here.
    high: AtomicUsize,
    allocations: AtomicUsize,
    frees: AtomicUsize,
    live: AtomicUsize,
    live_bytes: AtomicUsize,
    wrong: AtomicUsize,
    first_wrong: AtomicU8,
}

impl<A: Allocator> Counting<A> {
    pub const fn new(inner: A) -> Counting<A> {
        Counting {
            inner,
            slots: [Slot::EMPTY; SLOTS],
            high: AtomicUsize::new(0),
            allocations: AtomicUsize::new(0),
            frees: AtomicUsize::new(0),
            live: AtomicUsize::new(0),
            live_bytes: AtomicUsize::new(0),
            wrong: AtomicUsize::new(0),
            first_wrong: AtomicU8::new(0),
        }
    }

    /// Allocations and growths made so far: a grown block takes a new sequence number, so a
    /// leak names its last growth.
    pub fn allocations(&self) -> usize {
        self.allocations.load(Acquire)
    }

    pub fn frees(&self) -> usize {
        self.frees.load(Acquire)
    }

    /// Blocks live now.
    pub fn live(&self) -> usize {
        self.live.load(Acquire)
    }

    pub fn live_bytes(&self) -> usize {
        self.live_bytes.load(Acquire)
    }

    /// Calls `each` with every live block's address and layout, in table order.
    pub fn live_blocks(&self, mut each: impl FnMut(usize, Layout)) {
        for slot in self.slots.iter().take(self.high.load(Acquire)) {
            let addr = slot.addr.load(Acquire);
            if addr > CLAIMED {
                let (size, align) = (slot.size.load(Relaxed), slot.align.load(Relaxed));
                if let Ok(layout) = Layout::from_size_align(size, align) {
                    each(addr, layout);
                }
            }
        }
    }

    /// Nothing live and nothing done wrong; else what is.
    pub fn check(&self) -> Result<(), Leaked> {
        let wrong = self.wrong.load(Acquire);
        let live = self.live();
        if wrong == 0 && live == 0 {
            return Ok(());
        }
        let mut first = [None; 4];
        for slot in self.slots.iter().take(self.high.load(Acquire)) {
            if slot.addr.load(Acquire) <= CLAIMED {
                continue;
            }
            let block =
                Block { seq: slot.seq.load(Relaxed), size: slot.size.load(Relaxed), align: slot.align.load(Relaxed) };
            // Keep the four of lowest sequence number, in order.
            let mut carried = Some(block);
            for kept in &mut first {
                match (*kept, carried) {
                    (None, Some(_)) => {
                        *kept = carried;
                        carried = None;
                    }
                    (Some(old), Some(new)) if new.seq < old.seq => {
                        *kept = Some(new);
                        carried = Some(old);
                    }
                    (Some(_), Some(_)) | (None, None) | (Some(_), None) => {}
                }
            }
        }
        Err(Leaked {
            live,
            live_bytes: self.live_bytes(),
            first,
            wrong,
            first_wrong: if wrong == 0 { None } else { Wrong::from_code(self.first_wrong.load(Acquire)) },
        })
    }

    /// [`Counting::check`], panicking with what is live or wrong.
    #[track_caller]
    pub fn assert_empty(&self) {
        if let Err(leaked) = self.check() {
            panic!("blaze_own::testing::Counting: {leaked}");
        }
    }

    fn record(&self, wrong: Wrong) {
        // Publish the cause before the count. Even a losing writer acquires the
        // winner's cause before releasing its count to an acquiring check().
        let _ = self.first_wrong.compare_exchange(0, u8::from(wrong), AcqRel, Acquire);
        // Zero means no errors. Never wrap back to it and hide the first cause.
        let mut count = self.wrong.load(Acquire);
        while count < usize::MAX {
            match self.wrong.compare_exchange_weak(count, count + 1, AcqRel, Acquire) {
                Ok(_) => return,
                Err(actual) => count = actual,
            }
        }
    }

    /// Writes a claimed slot's fields, then publishes `addr` (a block's, or [`FREE`]).
    fn publish(slot: &Slot, addr: usize, layout: Layout, seq: usize) {
        slot.size.store(layout.size(), Relaxed);
        slot.align.store(layout.align(), Relaxed);
        slot.seq.store(seq, Relaxed);
        // Release: the fields are written before the address says they are readable, and read
        // (by `claim`) before a free offers the slot again.
        slot.addr.store(addr, Release);
    }

    /// Enters a new block in the table; `false` when the table is full.
    fn enter(&self, addr: usize, layout: Layout, seq: usize) -> bool {
        for (at, slot) in self.slots.iter().enumerate() {
            // Acquire: the slot's last free (a release store of FREE) happens before its reuse.
            if slot.addr.compare_exchange(FREE, CLAIMED, Acquire, Relaxed).is_err() {
                continue;
            }
            Counting::<A>::publish(slot, addr, layout, seq);
            self.high.fetch_max(at + 1, AcqRel);
            self.live.fetch_add(1, AcqRel);
            self.live_bytes.fetch_add(layout.size(), AcqRel);
            return true;
        }
        false
    }

    /// Claims the slot of the live block at `addr` (its address word now [`CLAIMED`]): the
    /// slot, the layout the block has and its sequence number; `None` when it is not live.
    fn claim(&self, addr: usize) -> Option<(&Slot, Layout, usize)> {
        if addr <= CLAIMED {
            return None;
        }
        for slot in self.slots.iter().take(self.high.load(Acquire)) {
            // Acquire: pairs with `publish`'s release store, so the fields read are the block's.
            if slot.addr.compare_exchange(addr, CLAIMED, Acquire, Relaxed).is_err() {
                continue;
            }
            let (size, align) = (slot.size.load(Relaxed), slot.align.load(Relaxed));
            // SAFETY: the fields were written from a `Layout` (`publish`).
            let layout = unsafe { Layout::from_size_align_unchecked(size, align) };
            return Some((slot, layout, slot.seq.load(Relaxed)));
        }
        None
    }

    /// A block taken out of the table: its slot freed and the counts lowered.
    fn forget(&self, slot: &Slot, made: Layout) {
        Counting::<A>::publish(slot, FREE, made, 0);
        self.live.fetch_sub(1, AcqRel);
        self.live_bytes.fetch_sub(made.size(), AcqRel);
    }

    /// The claimed block, resized by `inner` (`resize`) to `new`, back in its slot: with a fresh
    /// sequence number and poisoned new bytes when it grew. Refused, with nothing passed on,
    /// when `old` is not the layout it was made with.
    fn resize(
        &self,
        ptr: NonNull<u8>,
        old: Layout,
        new: Layout,
        grew: bool,
        resize: impl FnOnce(&A, Layout) -> Result<NonNull<[u8]>, AllocError>,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if new.size() == 0 {
            self.record(Wrong::ZeroSize);
            return Err(AllocError);
        }
        let addr = ptr.as_ptr() as usize;
        let Some((slot, made, seq)) = self.claim(addr) else {
            self.record(Wrong::NotLive);
            return Err(AllocError);
        };
        if made != old {
            self.record(Wrong::OtherLayout);
            Counting::<A>::publish(slot, addr, made, seq);
            return Err(AllocError);
        }
        match resize(&self.inner, made) {
            Err(refused) => {
                Counting::<A>::publish(slot, addr, made, seq);
                Err(refused)
            }
            Ok(block) => {
                let seq = if grew { self.allocations.fetch_add(1, AcqRel) } else { seq };
                let start = block.cast::<u8>();
                Counting::<A>::publish(slot, start.as_ptr() as usize, new, seq);
                self.live_bytes.fetch_sub(made.size(), AcqRel);
                self.live_bytes.fetch_add(new.size(), AcqRel);
                if grew {
                    // SAFETY: the block has `new.size()` bytes; those past `made.size()` are new.
                    unsafe { start.as_ptr().add(made.size()).write_bytes(POISON, new.size() - made.size()) };
                }
                Ok(NonNull::slice_from_raw_parts(start, new.size()))
            }
        }
    }
}

// SAFETY: blocks come from `inner` for the layout asked; a free, growth or shrink is passed to
// `inner` only for a live block with the layout it was made with (anything else is recorded
// and not passed on), and the table follows each block to where `inner` moved it.
unsafe impl<A: Allocator> Allocator for Counting<A> {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            self.record(Wrong::ZeroSize);
            return Err(AllocError);
        }
        let block = self.inner.allocate(layout)?;
        let addr = block.cast::<u8>().as_ptr() as usize;
        let seq = self.allocations.fetch_add(1, AcqRel);
        if !self.enter(addr, layout, seq) {
            self.record(Wrong::TableFull);
            // SAFETY: just allocated from `inner` with `layout`, never handed out.
            unsafe { self.inner.deallocate(block.cast(), layout) };
            return Err(AllocError);
        }
        // SAFETY: the block has at least `layout.size()` bytes, just allocated and unused.
        unsafe { block.cast::<u8>().as_ptr().write_bytes(POISON, layout.size()) };
        Ok(NonNull::slice_from_raw_parts(block.cast(), layout.size()))
    }

    /// # Safety
    /// Relinquish a live block from this allocator with a layout that fits it.
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        match self.claim(ptr.as_ptr() as usize) {
            None => self.record(Wrong::NotLive),
            Some((slot, made, _seq)) => {
                if made != layout {
                    self.record(Wrong::OtherLayout);
                }
                self.forget(slot, made);
                self.frees.fetch_add(1, AcqRel);
                // SAFETY: the block was live and `inner`'s, made with `made`; it is out of the
                // table, so it is freed once.
                unsafe { self.inner.deallocate(ptr, made) };
            }
        }
    }

    /// # Safety
    /// Pass a live block from this allocator with a fitting old layout and a new size at least as large.
    unsafe fn grow(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: `ptr` is a live block of `inner` made with `made` (checked by `resize`), and
        // `new` is at least as large (the caller's contract).
        self.resize(ptr, old, new, true, |inner, made| unsafe { inner.grow(ptr, made, new) })
    }

    /// # Safety
    /// Pass a live block from this allocator with a fitting old layout and a new size no larger.
    unsafe fn shrink(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: `ptr` is a live block of `inner` made with `made` (checked by `resize`), and
        // `new` is at most as large (the caller's contract).
        self.resize(ptr, old, new, false, |inner, made| unsafe { inner.shrink(ptr, made, new) })
    }
}

/// An allocator over `A` that refuses its `n`-th allocation or growth, counted from 0 (one
/// refusal; then it grants again). Shrinks and frees are passed on uncounted.
pub struct FailAt<A: Allocator> {
    inner: A,
    /// The index of the event to refuse; `usize::MAX` for none.
    at: AtomicUsize,
    seen: AtomicUsize,
}

impl<A: Allocator> FailAt<A> {
    /// Refuses the allocation or growth numbered `n`.
    pub const fn at(inner: A, n: usize) -> FailAt<A> {
        FailAt { inner, at: AtomicUsize::new(n), seen: AtomicUsize::new(0) }
    }

    /// Refuses nothing until [`FailAt::fail_at`] says.
    pub const fn never(inner: A) -> FailAt<A> {
        FailAt::at(inner, usize::MAX)
    }

    /// From now on, refuses the event numbered `n` (as [`FailAt::seen`] counts) instead.
    pub fn fail_at(&self, n: usize) {
        self.at.store(n, Release);
    }

    /// Allocations and growths asked for so far, refused ones included.
    pub fn seen(&self) -> usize {
        self.seen.load(Acquire)
    }

    pub fn inner(&self) -> &A {
        &self.inner
    }

    /// Counts one event; whether it is the one to refuse.
    fn refuses(&self) -> bool {
        self.seen.fetch_add(1, AcqRel) == self.at.load(Acquire)
    }
}

// SAFETY: every block is `inner`'s, passed through unchanged; a refusal returns before asking.
unsafe impl<A: Allocator> Allocator for FailAt<A> {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if self.refuses() {
            return Err(AllocError);
        }
        self.inner.allocate(layout)
    }

    fn allocate_zeroed(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if self.refuses() {
            return Err(AllocError);
        }
        self.inner.allocate_zeroed(layout)
    }

    /// # Safety
    /// Relinquish a live block from this allocator with a layout that fits it.
    unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.inner.deallocate(ptr, layout) }
    }

    /// # Safety
    /// Pass a live block from this allocator with a fitting old layout and a new size at least as large.
    unsafe fn grow(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if self.refuses() {
            return Err(AllocError);
        }
        // SAFETY: the caller's contract, passed on.
        unsafe { self.inner.grow(ptr, old, new) }
    }

    /// # Safety
    /// Pass a live block from this allocator with a fitting old layout and a new size at least as large.
    unsafe fn grow_zeroed(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if self.refuses() {
            return Err(AllocError);
        }
        // SAFETY: the caller's contract, passed on.
        unsafe { self.inner.grow_zeroed(ptr, old, new) }
    }

    /// # Safety
    /// Pass a live block from this allocator with a fitting old layout and a new size no larger.
    unsafe fn shrink(&self, ptr: NonNull<u8>, old: Layout, new: Layout) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: the caller's contract, passed on.
        unsafe { self.inner.shrink(ptr, old, new) }
    }
}

/// What [`every_failure`] refused.
#[derive(Debug)]
pub enum EveryFailure<E> {
    /// The run with nothing refused failed.
    CleanRunFailed(E),
    /// With event `at` refused, the run succeeded anyway: the refusal was swallowed (rule 3).
    Swallowed { at: usize },
    /// With event `at` refused, the run asked for only `seen` events, so the refusal never
    /// happened: the closure does not allocate the same way each time.
    NotReached { at: usize, seen: usize },
    /// A run (`at` refused, or `None` for the clean run) left blocks live or used the allocator
    /// wrong.
    Leaked { at: Option<usize>, leaked: Leaked },
}

impl<E: fmt::Display> fmt::Display for EveryFailure<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EveryFailure::CleanRunFailed(error) => write!(f, "the run with nothing refused failed: {error}"),
            EveryFailure::Swallowed { at } => {
                write!(f, "with allocation or growth #{at} refused the run still succeeded: the refusal was swallowed")
            }
            EveryFailure::NotReached { at, seen } => write!(
                f,
                "allocation or growth #{at} was to be refused, but the run asked for only {seen}: it does not allocate the same way each run"
            ),
            EveryFailure::Leaked { at: Some(at), leaked } => {
                write!(f, "with allocation or growth #{at} refused: {leaked}")
            }
            EveryFailure::Leaked { at: None, leaked } => write!(f, "with nothing refused: {leaked}"),
        }
    }
}

/// Failure points [`every_failure`] tries under Miri at most. Each point reruns the whole
/// closure, so the cost is the square of its size, which the interpreter cannot pay.
pub const MIRI_FAILURE_POINTS: usize = 24;

/// The allocations and growths to refuse, one run each: all `events` of them, or under Miri
/// [`MIRI_FAILURE_POINTS`] spread evenly from the first to the last, so the early growth, the
/// middle and the last allocation are each still refused once.
fn failure_points(events: usize) -> impl Iterator<Item = usize> {
    let tried = if cfg!(miri) { events.min(MIRI_FAILURE_POINTS) } else { events };
    (0..tried).map(move |i| {
        if tried == events {
            return i;
        }
        // Only the sampled path reaches here. Divide before scaling so even
        // usize::MAX events fit. The remainder product is bounded by 23².
        let span = events - 1;
        let steps = tried - 1;
        i * (span / steps) + i * (span % steps) / steps
    })
}

/// Runs `run` once with nothing refused, counting its allocations and growths, then once per
/// one of them with that one refused (see the module; under Miri, [`MIRI_FAILURE_POINTS`] of
/// them spread evenly); the number of events, or the first run that broke the rule.
///
/// `run` gets the allocator to build with; what it returns cannot borrow it, so everything it
/// made is dropped by the time it returns, and anything still live is a leak.
pub fn every_failure<'b, B: Allocator, T, E>(
    base: &'b B,
    mut run: impl FnMut(&FailAt<Counting<&'b B>>) -> Result<T, E>,
) -> Result<usize, EveryFailure<E>> {
    let clean = FailAt::never(Counting::new(base));
    let result = run(&clean);
    let events = clean.seen();
    let result = result.map(drop);
    clean.inner().check().map_err(|leaked| EveryFailure::Leaked { at: None, leaked })?;
    result.map_err(EveryFailure::CleanRunFailed)?;
    for at in failure_points(events) {
        let alloc = FailAt::at(Counting::new(base), at);
        let result = run(&alloc);
        let seen = alloc.seen();
        let ok = result.is_ok();
        drop(result);
        alloc.inner().check().map_err(|leaked| EveryFailure::Leaked { at: Some(at), leaked })?;
        if seen <= at {
            return Err(EveryFailure::NotReached { at, seen });
        }
        if ok {
            return Err(EveryFailure::Swallowed { at });
        }
    }
    Ok(events)
}

#[cfg(test)]
mod counting_tests {
    use core::alloc::{Allocator, Layout};

    use super::{Counting, TestHeap, Wrong};

    #[test]
    fn first_wrong_is_visible_with_its_count() {
        let counting = Counting::new(TestHeap);
        let layout = Layout::new::<u32>();
        let block = counting.allocate(layout).unwrap();

        // Pause the first writer after it claimed the cause, before it publishes
        // a count. The live block makes check() return the diagnostic either way.
        counting.first_wrong.store(u8::from(Wrong::ZeroSize), super::Release);
        let pending = counting.check().unwrap_err();
        assert_eq!((pending.wrong, pending.first_wrong), (0, None));

        // Another writer loses the cause CAS and publishes the first count.
        counting.record(Wrong::OtherLayout);
        let seen = counting.check().unwrap_err();
        assert_eq!((seen.wrong, seen.first_wrong), (1, Some(Wrong::ZeroSize)));
        // SAFETY: the live block was allocated above with this layout.
        unsafe { counting.deallocate(block.cast(), layout) };

        counting.wrong.store(usize::MAX - 1, super::Release);
        counting.record(Wrong::OtherLayout);
        counting.record(Wrong::OtherLayout);
        let saturated = counting.check().unwrap_err();
        assert_eq!((saturated.wrong, saturated.first_wrong), (usize::MAX, Some(Wrong::ZeroSize)));
    }

    #[cfg(miri)]
    #[test]
    fn sampled_failure_points_reach_the_last_event_without_overflow() {
        assert_eq!(super::failure_points(usize::MAX).last(), Some(usize::MAX - 1));
    }

    #[test]
    fn counting_shrink_to_zero_records_zero_size_and_keeps_block_live() {
        let counting = Counting::new(TestHeap);
        let l16 = Layout::from_size_align(16, 1).unwrap();
        let l0 = Layout::from_size_align(0, 1).unwrap();
        let block = counting.allocate(l16).unwrap();

        // SAFETY: `block` is live with layout `l16` and `l0.size() <= l16.size()`.
        assert!(unsafe { counting.shrink(block.cast(), l16, l0) }.is_err());
        assert_eq!(counting.live(), 1);
        assert_eq!(counting.live_bytes(), 16);

        // SAFETY: `block` was left intact when `shrink` returned `Err`.
        unsafe { counting.deallocate(block.cast(), l16) };
        let leaked = counting.check().unwrap_err();
        assert_eq!(leaked.live, 0);
        assert_eq!(leaked.first_wrong, Some(Wrong::ZeroSize));
    }
}
