//! [`Column<T>`]: an append-only column any number of threads push to at once, over a
//! reserved region (docs/plan/design/end-state.md D179: tables are append-only, values are
//! immutable once published). The column for interners and shared tables: a push claims an
//! index with a bounded atomic increment, writes the value in place and publishes it with one release
//! store of its ready byte; a read is a bounds check against the committed length and one
//! acquire load of the ready byte, and writes nothing.
//!
//! It never moves, so `&T` from [`Column::get`] lives as long as the column, and an index is a
//! stable `u32` ID. Values are never changed or removed once published, but through
//! [`Column::get_mut`] by the column's only user.
//!
//! Cost per push: one uncontended CAS (once a block through [`Column::claim`]), a store of the
//! value and one release store of its byte, no read-modify-write: a byte per value is what
//! lets two pushers publish neighbours without sharing a word, for 1 byte of reserved address
//! space per value. A commit system call per quarter of growth. Per read: a bounds check and
//! one acquire load of the ready byte.

use core::{
    fmt,
    marker::PhantomData,
    mem,
    sync::atomic::{AtomicU8, AtomicU64, AtomicUsize, Ordering},
};

use crate::{MemError, Region, Tag};

/// Column numbers, so a [`Block`] fills only the column that claimed it; never reused.
static NEXT_ID: AtomicU64 = AtomicU64::new(1);

/// 128-byte cache-line padded counter so concurrent `push`/`claim` RMWs on `claimed` never
/// false-share with lock-free reader loads of `ready.committed()` (rule 86).
#[repr(align(128))]
struct Padded<T>(T);

pub struct Column<T> {
    values: Region,
    ready: Region,
    claimed: Padded<AtomicUsize>,
    max: usize,
    id: u64,
    // Invariant in T: a shared borrow can insert values retained by the original owner.
    _owns: PhantomData<(T, fn(T))>,
}

// SAFETY: a value is written once by the pusher that claimed its index, before its ready byte
// is set with release, and read only after the byte is seen with acquire; `T: Send` lets a value
// made on one thread be dropped on another, `T: Sync` lets every thread read it.
unsafe impl<T: Send + Sync> Sync for Column<T> {}

/// A ready byte's value once its value is published; committed memory starts zeroed.
const READY: u8 = 1;

/// Indices of one [`Column`] claimed at once by [`Column::claim`], published in order by
/// [`Column::fill`]. Not `Clone`: each index is written by the one holder of its block.
#[derive(Debug)]
pub struct Block {
    column: u64,
    next: u32,
    end: u32,
}

impl Block {
    /// A block with no index left: what a writer holds before its first claim.
    pub const EMPTY: Block = Block { column: 0, next: 0, end: 0 };

    pub fn is_spent(&self) -> bool {
        self.next == self.end
    }

    /// Indices left to fill.
    pub fn remaining(&self) -> u32 {
        self.end - self.next
    }
}

impl<T> Column<T> {
    const SIZE: usize = {
        assert!(mem::size_of::<T>() != 0, "a column of a zero-sized type holds nothing");
        assert!(mem::align_of::<T>() <= 4096, "a column's values align to at most a page");
        mem::size_of::<T>()
    };

    /// A column of at most `max` values for `tag` (at most `u32::MAX`), on huge pages where
    /// the kernel offers them.
    pub fn new(max: usize, tag: Tag) -> Result<Column<T>, MemError> {
        let max = max.min(crate::index(u32::MAX));
        let bytes = max.checked_mul(Self::SIZE).ok_or(MemError::TooLarge {
            tag,
            what: "a column's length",
            wanted: max,
        })?;
        Ok(Column {
            values: Region::reserve_huge(bytes, tag)?,
            ready: Region::reserve(max.max(1), tag)?,
            claimed: Padded(AtomicUsize::new(0)),
            max,
            id: NEXT_ID
                .fetch_update(Ordering::Relaxed, Ordering::Relaxed, |id| id.checked_add(1))
                .map_err(|last| MemError::TooLarge {
                    tag,
                    what: "the number of column IDs",
                    wanted: usize::try_from(last).unwrap_or(usize::MAX),
                })?,
            _owns: PhantomData,
        })
    }

    pub fn max_len(&self) -> usize {
        self.max
    }

    /// Indices claimed so far; a pusher between its claim and its publish has one of them, not
    /// yet readable. Indices of claimed blocks count whether filled or not.
    pub fn len(&self) -> usize {
        self.claimed.0.load(Ordering::Relaxed)
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn ready(&self, index: usize) -> Option<&AtomicU8> {
        if index >= self.ready.committed() {
            return None;
        }
        // SAFETY: the byte is committed (checked just now), and committed memory is zeroed by
        // the kernel, a valid byte-aligned `AtomicU8`. Only atomic accesses follow and
        // the region stays committed for the borrow.
        Some(unsafe { self.ready.at(index).cast::<AtomicU8>().as_ref() })
    }

    /// Appends `value`; returns its index, readable by every thread from now on.
    pub fn push(&self, value: T) -> Result<u32, MemError> {
        let block = self.claim_with(1, |end| self.prepare(end))?;
        self.publish(block.next, value)
    }

    /// Claims `count` consecutive indices atomically, for the caller to publish one at
    /// a time with [`Column::fill`]: writers that take indices in blocks share the counter once a
    /// block, not once a value. An index of a block never filled stays unreadable.
    pub fn claim(&self, count: u32) -> Result<Block, MemError> {
        self.claim_with(crate::index(count), |_| Ok(()))
    }

    fn claim_with(
        &self,
        count: usize,
        prepare: impl Fn(usize) -> Result<(), MemError>,
    ) -> Result<Block, MemError> {
        let mut start = self.claimed.0.load(Ordering::Relaxed);
        loop {
            let end = start.checked_add(count).filter(|&end| end <= self.max)
                .ok_or_else(|| self.exhausted(start.saturating_add(count)))?;
            let block = Block {
                column: self.id,
                next: u32::try_from(start).map_err(|_overflow| self.exhausted(start))?,
                end: u32::try_from(end).map_err(|_overflow| self.exhausted(end))?,
            };
            // A single push cannot return a retryable block on commit failure. Prepare
            // its pages first. Losing the CAS only leaves those pages warm for the winner.
            prepare(end)?;
            match self.claimed.0.compare_exchange_weak(
                start, end, Ordering::Relaxed, Ordering::Relaxed,
            ) {
                Ok(_) => return Ok(block),
                Err(now) => start = now,
            }
        }
    }

    /// Publishes `value` at `block`'s next index, readable by every thread from now on, and
    /// returns that index. Stops when `block` is spent or another column's.
    #[track_caller]
    pub fn fill(&self, block: &mut Block, value: T) -> Result<u32, MemError> {
        assert!(block.column == self.id, "a block fills only the column that claimed it");
        assert!(!block.is_spent(), "a spent block fills nothing");
        let index = crate::index(block.next);
        self.prepare(index + 1)?;
        let id = self.publish(block.next, value)?;
        block.next += 1;
        Ok(id)
    }

    fn exhausted(&self, wanted: usize) -> MemError {
        MemError::Exhausted {
            tag: self.values.tag(),
            reserved: self.max * Self::SIZE,
            wanted: wanted.saturating_mul(Self::SIZE),
        }
    }

    fn prepare(&self, end: usize) -> Result<(), MemError> {
        self.values.ensure(end * Self::SIZE)?;
        self.ready.ensure(end)
    }

    /// Writes `value` at the prepared `index` owned by this claim, and sets its ready byte.
    fn publish(&self, id: u32, value: T) -> Result<u32, MemError> {
        let index = crate::index(id);
        let ready = self.ready(index).ok_or_else(|| self.exhausted(index + 1))?;
        let slot = self.values.at(index * Self::SIZE).cast::<T>();
        // SAFETY: the slot is committed, aligned and owned by one successful atomic claim.
        // A Block names its column and cannot be cloned. Readers wait for the ready byte.
        unsafe { slot.as_ptr().write(value) };
        // Release: the value's bytes are seen by a reader that sees the byte. The byte is this
        // pusher's alone, so a plain store publishes it.
        ready.store(READY, Ordering::Release);
        Ok(id)
    }

    /// The value at `index` once it is published.
    #[inline]
    pub fn get(&self, index: u32) -> Option<&T> {
        let index = crate::index(index);
        if self.ready(index)?.load(Ordering::Acquire) != READY {
            return None;
        }
        // SAFETY: the ready byte is set, so the value was written whole before it (release,
        // acquire above) at a claimed, committed index below max. Page alignment and SIZE
        // give T alignment, and the slot cannot be replaced during this shared borrow.
        Some(unsafe { self.values.at(index * Self::SIZE).cast::<T>().as_ref() })
    }

    /// The value at `index` once it is published, for the column's only user.
    #[inline]
    pub fn get_mut(&mut self, index: u32) -> Option<&mut T> {
        let index = crate::index(index);
        if self.ready(index)?.load(Ordering::Relaxed) != READY {
            return None;
        }
        // SAFETY: the ready byte is set, so the value was written whole; `&mut self` excludes
        // every other reader and writer, and the value lives as long as `self`.
        Some(unsafe { self.values.at(index * Self::SIZE).cast::<T>().as_mut() })
    }

    /// Every published value with its index, in index order.
    pub fn iter(&self) -> impl Iterator<Item = (u32, &T)> {
        (0..u32::MAX).take(self.len()).filter_map(|index| Some((index, self.get(index)?)))
    }
}

struct DropReady<'a, T> {
    column: &'a mut Column<T>,
    remaining: core::ops::Range<usize>,
}

impl<T> DropReady<'_, T> {
    fn drain(&mut self) {
        // Advance before calling user code so unwinding resumes at the next claim.
        for index in self.remaining.by_ref() {
            if self.column.ready(index).is_some_and(|byte| byte.load(Ordering::Acquire) == READY) {
                let slot = self.column.values.at(index * Column::<T>::SIZE).cast::<T>();
                // SAFETY: exclusive access excludes readers. Each published slot is visited
                // once, and both regions outlive this guard even during unwind.
                unsafe { slot.as_ptr().drop_in_place() };
            }
        }
    }
}

impl<T> Drop for DropReady<'_, T> {
    fn drop(&mut self) {
        self.drain();
    }
}

impl<T> Drop for Column<T> {
    fn drop(&mut self) {
        if !mem::needs_drop::<T>() {
            return;
        }
        // Claims are lazy. The untouched tail has no ready bytes and owns no values.
        let remaining = 0..self.len().min(self.ready.committed());
        DropReady { column: self, remaining }.drain();
    }
}

impl<T: fmt::Debug> fmt::Debug for Column<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

#[cfg(all(test, not(blaze_check), panic = "unwind"))]
#[test]
fn column_drop_resumes_past_a_panicking_value_and_an_unfilled_claim() {
    use core::cell::Cell;

    struct Value<'a>(&'a Cell<usize>, usize);

    impl Drop for Value<'_> {
        fn drop(&mut self) {
            self.0.set(self.0.get() + 1);
            if self.1 == 1 {
                panic!("second column value");
            }
        }
    }

    let counts = [Cell::new(0), Cell::new(0), Cell::new(0)];
    let column = Column::new(4, Tag::Other).expect("reserve");
    column.push(Value(&counts[0], 0)).expect("first");
    column.push(Value(&counts[1], 1)).expect("second");
    column.claim(1).expect("unfilled");
    column.push(Value(&counts[2], 2)).expect("last");
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drop(column)));
    assert!(result.is_err());
    assert_eq!(counts.map(Cell::into_inner), [1, 1, 1]);
}
