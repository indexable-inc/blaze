//! The sample ring: a fixed number of [`SampleEntry`] slots, allocated once before any thread is
//! sampled, one producer (the macOS control thread, or one Linux thread's signal handler) and one
//! consumer (attribution). A push into a full ring is counted as dropped, never waited for: the
//! producer may be running with a thread stopped or inside a signal handler, where it must not
//! wait, lock or allocate.
//!
//! Every slot field is an atomic, so the producer and the consumer never race on plain memory:
//! the producer fills a slot with relaxed stores and then publishes it with a release store of
//! `tail`; the consumer reads `tail` with acquire, the slot with relaxed loads, and gives the slot
//! back with a release store of `head`, which the producer reads with acquire before it reuses the
//! slot. The planted bug [`Plant::PublishBeforeWrite`] moves the publish before the fill; the
//! interleaving test (ring_wait.rs, under `--cfg blaze_check`) catches it.

#[cfg(blaze_check)]
use blaze_check::sync::atomic::{AtomicU64, Ordering};
#[cfg(not(blaze_check))]
use core::sync::atomic::{AtomicU64, Ordering};
use core::num::NonZeroU64;

use blaze_own::SharedAlloc;

use blaze_tier::sample::SampleEntry;

use super::{SampleError, Slots};

/// A planted bug for the ring's interleaving control (rule 53). `pub(crate)`: only the tests
/// choose.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Plant {
    None,
    /// The slot is published (`tail` moved) before its fields are written: the consumer can read
    /// a slot's old contents as a new entry.
    #[cfg_attr(not(all(test, blaze_check)), expect(dead_code, reason = "the ring's planted-bug control (ring_wait.rs)"))]
    PublishBeforeWrite,
}

/// One slot: an entry's fields as atomics (`word` in the low half of the last, `thread` in the
/// high half).
struct Slot {
    pc: AtomicU64,
    lr: AtomicU64,
    fp: AtomicU64,
    frame_ret: AtomicU64,
    word_thread: AtomicU64,
}

impl Slot {
    fn empty() -> Slot {
        Slot {
            pc: AtomicU64::new(0),
            lr: AtomicU64::new(0),
            fp: AtomicU64::new(0),
            frame_ret: AtomicU64::new(0),
            word_thread: AtomicU64::new(0),
        }
    }

    fn write(&self, entry: SampleEntry) {
        self.pc.store(entry.pc, Ordering::Relaxed);
        self.lr.store(entry.lr, Ordering::Relaxed);
        self.fp.store(entry.fp, Ordering::Relaxed);
        self.frame_ret.store(entry.frame_ret, Ordering::Relaxed);
        self.word_thread.store(u64::from(entry.word) | (u64::from(entry.thread) << 32), Ordering::Relaxed);
    }

    fn read(&self) -> SampleEntry {
        let [a, b, c, d, e, f, g, h] = self.word_thread.load(Ordering::Relaxed).to_le_bytes();
        SampleEntry {
            pc: self.pc.load(Ordering::Relaxed),
            lr: self.lr.load(Ordering::Relaxed),
            fp: self.fp.load(Ordering::Relaxed),
            frame_ret: self.frame_ret.load(Ordering::Relaxed),
            // The low and the high 32 bits: each fits a `u32` exactly.
            word: u32::from_le_bytes([a, b, c, d]),
            thread: u32::from_le_bytes([e, f, g, h]),
        }
    }
}

/// A fixed single-producer single-consumer ring of sample entries with a dropped count.
pub struct Ring<'a> {
    slots: Slots<'a, Slot>,
    capacity: NonZeroU64,
    /// Entries pushed (the producer's position); only the producer stores it.
    tail: AtomicU64,
    /// Entries taken (the consumer's position); only the consumer stores it.
    head: AtomicU64,
    /// Pushes refused because the ring was full.
    dropped: AtomicU64,
}

impl<'a> Ring<'a> {
    /// A ring of `capacity` slots, all allocated now in `alloc`; refused by name when `capacity`
    /// is zero or the slots cannot be allocated.
    pub fn try_new_in(capacity: u32, alloc: SharedAlloc<'a>) -> Result<Ring<'a>, SampleError> {
        let Some(count) = NonZeroU64::new(u64::from(capacity)) else {
            return Err(SampleError::Zero { what: "the sample ring's capacity" });
        };
        let slots = super::slots(capacity, "the sample ring", alloc, || Ok(Slot::empty()))?;
        Ok(Ring { slots, capacity: count, tail: AtomicU64::new(0), head: AtomicU64::new(0), dropped: AtomicU64::new(0) })
    }

    pub fn capacity(&self) -> u64 {
        self.capacity.get()
    }

    /// Pushes refused because the ring was full, so far.
    pub fn dropped(&self) -> u64 {
        self.dropped.load(Ordering::Relaxed)
    }

    /// The producer's push: `true` when `entry` was stored, `false` (and counted) when the ring
    /// was full. Only one thread at a time may push (the ring's one producer). Takes no lock,
    /// allocates nothing, waits for nothing and cannot panic: it runs with a thread stopped or
    /// inside a signal handler.
    pub fn push(&self, entry: SampleEntry) -> bool {
        self.push_with(entry, Plant::None)
    }

    pub(crate) fn push_with(&self, entry: SampleEntry, plant: Plant) -> bool {
        let tail = self.tail.load(Ordering::Relaxed);
        let head = self.head.load(Ordering::Acquire);
        if tail.wrapping_sub(head) >= self.capacity.get() {
            self.dropped.fetch_add(1, Ordering::Relaxed);
            return false;
        }
        // `% NonZeroU64` cannot divide by zero, and the result is below the slot count, which the
        // constructor made equal to the capacity: `get` always finds the slot.
        let Some(slot) = self.slots.0.as_slice().get(usize::from_ne_bytes((tail % self.capacity).to_ne_bytes())) else {
            self.dropped.fetch_add(1, Ordering::Relaxed);
            return false;
        };
        if plant == Plant::PublishBeforeWrite {
            self.tail.store(tail.wrapping_add(1), Ordering::Release);
            slot.write(entry);
            return true;
        }
        slot.write(entry);
        self.tail.store(tail.wrapping_add(1), Ordering::Release);
        true
    }

    /// The consumer's take: the oldest entry not yet taken, or `None` when the ring is empty. Only
    /// one thread at a time may take (the ring's one consumer).
    pub fn pop(&self) -> Option<SampleEntry> {
        let head = self.head.load(Ordering::Relaxed);
        let tail = self.tail.load(Ordering::Acquire);
        if head == tail {
            return None;
        }
        let slot = self.slots.0.as_slice().get(usize::from_ne_bytes((head % self.capacity).to_ne_bytes()))?;
        let entry = slot.read();
        self.head.store(head.wrapping_add(1), Ordering::Release);
        Some(entry)
    }

    /// Takes every entry present now, oldest first, into `each`; returns how many.
    pub fn drain(&self, mut each: impl FnMut(SampleEntry)) -> u64 {
        // Snapshot the producer boundary once. A producer may refill every
        // slot as soon as pop releases it, even from within the callback.
        let head = self.head.load(Ordering::Relaxed);
        let available = self.tail.load(Ordering::Acquire).wrapping_sub(head).min(self.capacity());
        let mut count = 0u64;
        // A callback can itself pop or drain. Include those advances when
        // deciding whether we reached the snapshot, but not in our count.
        while self.head.load(Ordering::Relaxed).wrapping_sub(head) < available {
            let Some(entry) = self.pop() else { break };
            each(entry);
            count += 1;
        }
        count
    }
}
