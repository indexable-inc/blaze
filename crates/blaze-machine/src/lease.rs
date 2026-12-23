//! Kernel provided-buffer rings (`io_uring` `IORING_REGISTER_PBUF_RING` zero-copy Rx rings).
//!
//! Pure `#![no_std]`, zero dependencies, zero global heap, `#![forbid(unsafe_code)]`:
//!
//! - [`Brand<'id>`] + [`with_brand`]: zero-sized invariant lifetime brand tying leases to one ring.
//! - [`LeasedBuf<'io>`]: compact (`<= 12` bytes), `#[blaze::handle]`, `#[blaze::linear]`, NO `Drop`,
//!   branded by invariant [`Brand<'io>`] to prevent returns across fresh brand scopes.
//! - [`ReturnBuf<'io>`]: linear [`Request`] returning a [`LeasedBuf`] to the ring.
//! - [`BufferRing<'io, WORDS>`]: fixed-capacity inline bitset ring (`WORDS * 64` max slots,
//!   default `8` words = `512` slots) with O(1) slot tracking, double-return detection, drain
//!   verification, and [`LeasePlant`] planted-bug controls (rules 43 & 53).

use core::fmt;
use core::mem::size_of;
use core::sync::atomic::{AtomicU32, Ordering};

pub use blaze_fixed::{Brand, with_brand};
use crate::planted::{NoPlant, Planted, Plants};
use crate::{Handler, Perform, Request};

static NEXT_RING_ID: AtomicU32 = AtomicU32::new(1);

fn next_ring_id(counter: &AtomicU32) -> Result<u32, LeaseError> {
    let Ok(id) = counter.try_update(Ordering::Relaxed, Ordering::Relaxed, |cur| {
        cur.checked_add(1)
    }) else {
        return Err(LeaseError::RingIdExhausted);
    };
    Ok(id)
}

#[cfg(test)]
#[test]
fn exhausted_ring_ids_never_wrap() {
    let counter = AtomicU32::new(u32::MAX - 1);
    assert_eq!(next_ring_id(&counter), Ok(u32::MAX - 1));
    assert_eq!(next_ring_id(&counter), Err(LeaseError::RingIdExhausted));
    assert_eq!(counter.load(Ordering::Relaxed), u32::MAX);
}

/// Default number of 64-bit bitset words in [`BufferRing`] (`8 * 64 = 512` Rx buffer slots).
pub const DEFAULT_RING_WORDS: usize = 8;

/// Buffer group identifier (`bgid`) for a kernel provided-buffer ring.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RingGroupId(pub u16);

/// Buffer slot identifier (`bid`) within a [`BufferRing`].
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct RingBufId(pub u16);

/// Zero-copy Rx buffer lease acquired from a [`BufferRing`].
///
/// Compact (`12` bytes), `#[blaze::handle]`, `#[blaze::linear]`, with NO `Drop`: must be returned
/// to its originating ring via [`ReturnBuf`].
#[blaze::handle]
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct LeasedBuf<'io> {
    ring_id: u32,
    group: RingGroupId,
    buf_id: RingBufId,
    len: u32,
    _brand: Brand<'io>,
}

// A larger handle makes the array length underflow at compile time.
const _: usize = 12 - size_of::<LeasedBuf<'_>>();

impl<'io> LeasedBuf<'io> {
    /// Buffer group (`bgid`) that owns this leased Rx slot.
    #[inline]
    pub const fn group(&self) -> RingGroupId {
        self.group
    }

    /// Buffer slot identifier (`bid`) within the owning [`BufferRing`].
    #[inline]
    pub const fn buf_id(&self) -> RingBufId {
        self.buf_id
    }

    /// Number of received bytes populated in this leased buffer.
    #[inline]
    pub const fn len(&self) -> u32 {
        self.len
    }

    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Wraps this lease in a linear [`ReturnBuf`] request to hand it back to its ring.
    #[blaze::consumes]
    #[inline]
    pub fn into_return(self) -> ReturnBuf<'io> {
        ReturnBuf { lease: self }
    }

    /// Discharge a completed return or a terminal rejection.
    #[blaze::consumes]
    #[inline]
    fn finish_return(self) {}

    #[cfg(test)]
    #[inline]
    pub(crate) const fn new_for_ring(
        ring_id: u32,
        group: RingGroupId,
        buf_id: RingBufId,
        len: u32,
        brand: Brand<'io>,
    ) -> Self {
        Self { ring_id, group, buf_id, len, _brand: brand }
    }
}

/// Linear [`Request`] that returns a [`LeasedBuf`] back to its kernel provided-buffer ring.
#[blaze::linear]
#[derive(Debug, PartialEq, Eq)]
pub struct ReturnBuf<'io> {
    pub lease: LeasedBuf<'io>,
}

impl<'io> ReturnBuf<'io> {
    #[inline]
    pub const fn new(lease: LeasedBuf<'io>) -> Self {
        Self { lease }
    }

    #[blaze::consumes]
    #[inline]
    pub fn into_lease(self) -> LeasedBuf<'io> {
        self.lease
    }
}

impl<'io> Request for ReturnBuf<'io> {
    type Answer<'s> = Result<(), LeaseError>;
}

/// Typed failure returned by [`BufferRing`] operations.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LeaseError {
    /// Requested ring capacity exceeds the inline bitset limit `WORDS * 64`.
    CapacityExceeded { requested: u16, max: usize },
    /// No free provided buffers remain in the ring.
    RingEmpty,
    /// Returned buffer id (or ring group) is not valid for this ring.
    InvalidBufId { buf_id: RingBufId },
    /// Returned buffer slot is already free in the ring (double-return).
    AlreadyReturned { buf_id: RingBufId },
    /// Drain check found unreturned buffer leases still outstanding.
    LeakedLeases { outstanding: u16 },
    /// Reusing a ring id could admit an old lease under the same brand.
    RingIdExhausted,
    /// The occupancy bitset and the outstanding count disagree.
    InconsistentSlots,
}

impl fmt::Display for LeaseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            LeaseError::RingIdExhausted => write!(f, "provided-buffer ring ids exhausted"),
            LeaseError::InconsistentSlots => write!(f, "provided-buffer ring slot count mismatch"),
            LeaseError::CapacityExceeded { requested, max } => {
                write!(
                    f,
                    "provided-buffer ring capacity {requested} exceeds inline bitset limit {max}"
                )
            }
            LeaseError::RingEmpty => write!(f, "provided-buffer ring has no free Rx buffers"),
            LeaseError::InvalidBufId { buf_id } => {
                write!(f, "invalid buffer id {} for provided-buffer ring", buf_id.0)
            }
            LeaseError::AlreadyReturned { buf_id } => {
                write!(f, "buffer id {} was already returned to provided-buffer ring", buf_id.0)
            }
            LeaseError::LeakedLeases { outstanding } => {
                write!(
                    f,
                    "provided-buffer ring still has {outstanding} unreturned lease(s) outstanding"
                )
            }
        }
    }
}

/// Planted-bug seam for [`BufferRing`] controls (rules 43 & 53).
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum LeasePlant {
    /// Planted bug: accept returning a slot that is already free (misses double-return).
    SkipDoubleReturnCheck,
    /// Planted bug: skip checking `outstanding == 0` during [`BufferRing::verify_drained_with`]
    /// (misses leaked leases).
    SkipLeakCheck,
}

impl Plants for LeasePlant {}

/// Fixed-capacity inline bitset-tracked kernel provided-buffer ring (`IORING_REGISTER_PBUF_RING`).
///
/// Tracks up to `WORDS * 64` Rx buffer slots in a zero-allocation inline bitset, branded with
/// invariant [`Brand<'io>`] and a unique runtime `ring_id` so leases cannot be returned across
/// rings even if a brand and group id are shared.
#[derive(Debug)]
pub struct BufferRing<'io, const WORDS: usize = DEFAULT_RING_WORDS> {
    ring_id: u32,
    group: RingGroupId,
    count: u16,
    outstanding: u16,
    next_word: u16,
    brand: Brand<'io>,
    in_flight_bits: [u64; WORDS],
}

impl<'io> BufferRing<'io, DEFAULT_RING_WORDS> {
    /// Creates a new provided-buffer ring with `count` available Rx slots (up to `512` slots).
    #[inline]
    pub fn new(group: RingGroupId, count: u16, brand: Brand<'io>) -> Result<Self, LeaseError> {
        Self::with_words(group, count, brand)
    }
}

impl<'io, const WORDS: usize> BufferRing<'io, WORDS> {
    /// Maximum Rx buffer slots supported by `WORDS` 64-bit bitset words.
    #[inline]
    pub const fn max_capacity() -> usize {
        WORDS.saturating_mul(64)
    }

    /// Creates a new provided-buffer ring with `count` available Rx slots (`count <= WORDS * 64`).
    pub fn with_words(
        group: RingGroupId,
        count: u16,
        brand: Brand<'io>,
    ) -> Result<Self, LeaseError> {
        let max = Self::max_capacity();
        if usize::from(count) > max {
            return Err(LeaseError::CapacityExceeded { requested: count, max });
        }
        Ok(Self {
            ring_id: next_ring_id(&NEXT_RING_ID)?,
            group,
            count,
            outstanding: 0,
            next_word: 0,
            brand,
            in_flight_bits: [0u64; WORDS],
        })
    }

    #[cfg(test)]
    #[inline]
    pub(crate) const fn ring_id(&self) -> u32 {
        self.ring_id
    }

    /// Buffer group identifier (`bgid`) of this ring.
    #[inline]
    pub const fn group(&self) -> RingGroupId {
        self.group
    }

    /// Total number of Rx buffer slots managed by this ring.
    #[inline]
    pub const fn capacity(&self) -> u16 {
        self.count
    }

    /// Number of Rx buffer leases currently checked out and not yet returned.
    #[inline]
    pub const fn outstanding(&self) -> u16 {
        self.outstanding
    }

    /// Number of Rx buffer slots currently free in the ring.
    #[inline]
    pub const fn available(&self) -> u16 {
        // Only acquisition increases outstanding, and it stops at count.
        self.count.abs_diff(self.outstanding)
    }

    /// Reports whether `buf_id` is currently leased out.
    #[inline]
    pub fn is_in_flight(&self, buf_id: RingBufId) -> bool {
        if buf_id.0 >= self.count {
            return false;
        }
        let idx = usize::from(buf_id.0);
        let word = idx / 64;
        let bit = 1u64 << (idx % 64);
        self.in_flight_bits.get(word).is_some_and(|&w| (w & bit) != 0)
    }

    /// Acquires one free Rx buffer slot from the ring for a completion of `len` bytes.
    pub fn acquire_for_rx(&mut self, len: u32) -> Result<LeasedBuf<'io>, LeaseError> {
        let outstanding = self.outstanding;
        if outstanding >= self.count {
            return Err(LeaseError::RingEmpty);
        }
        let next_count = outstanding + 1;
        let words = self.count.div_ceil(64);
        let start = self.next_word;
        if start >= words {
            return Err(LeaseError::InconsistentSlots);
        }
        for w in (start..words).chain(0..start) {
            let valid_mask = if w == self.count / 64 {
                !(u64::MAX << (self.count % 64))
            } else {
                u64::MAX
            };
            let slot = self.in_flight_bits.get_mut(usize::from(w))
                .ok_or(LeaseError::InconsistentSlots)?;
            let free_mask = valid_mask & !*slot;
            if free_mask != 0 {
                let Ok(bit) = u16::try_from(free_mask.trailing_zeros()) else {
                    return Err(LeaseError::InconsistentSlots);
                };
                // At most 1024 words. The word and bit occupy disjoint parts of the id.
                let id = (w << 6) | bit;
                *slot |= 1u64 << (id % 64);
                self.outstanding = next_count;
                self.next_word = w;
                return Ok(LeasedBuf {
                    ring_id: self.ring_id,
                    group: self.group,
                    buf_id: RingBufId(id),
                    len,
                    _brand: self.brand,
                });
            }
        }
        Err(LeaseError::InconsistentSlots)
    }

    /// Return to a known owner. Errors consume the request too. Use
    /// [`Self::try_release`] when dispatching between rings sharing a brand.
    #[blaze::consumes]
    #[inline]
    pub fn release(&mut self, req: ReturnBuf<'io>) -> Result<(), LeaseError> {
        self.release_with(req, NoPlant)
    }

    /// Preserve a rejected return so the caller can still drain its owner.
    /// Neither the slot nor the outstanding count changes on error.
    #[blaze::consumes]
    pub fn try_release(&mut self, req: ReturnBuf<'io>) -> Result<(), (ReturnBuf<'io>, LeaseError)> {
        if let Err(error) = self.release_slot(&req.lease, NoPlant) {
            return Err((req, error));
        }
        req.into_lease().finish_return();
        Ok(())
    }

    /// Returns a leased Rx buffer through the [`Planted`] seam for planted-bug controls.
    #[blaze::consumes]
    pub fn release_with<P: Planted<LeasePlant>>(
        &mut self,
        req: ReturnBuf<'io>,
        plant: P,
    ) -> Result<(), LeaseError> {
        let result = self.release_slot(&req.lease, plant);
        req.into_lease().finish_return();
        result
    }

    fn release_slot<P: Planted<LeasePlant>>(
        &mut self,
        lease: &LeasedBuf<'io>,
        plant: P,
    ) -> Result<(), LeaseError> {
        let buf_id = lease.buf_id;
        if lease.ring_id != self.ring_id || lease.group != self.group || buf_id.0 >= self.count {
            return Err(LeaseError::InvalidBufId { buf_id });
        }
        let idx = usize::from(buf_id.0);
        let word = idx / 64;
        let bit = 1u64 << (idx % 64);
        let Some(slot) = self.in_flight_bits.get_mut(word) else {
            return Err(LeaseError::InvalidBufId { buf_id });
        };
        let was_in_flight = (*slot & bit) != 0;
        if !was_in_flight {
            if !plant.has(LeasePlant::SkipDoubleReturnCheck) {
                return Err(LeaseError::AlreadyReturned { buf_id });
            }
            return Ok(());
        }
        self.outstanding = self.outstanding.checked_sub(1).ok_or(LeaseError::InconsistentSlots)?;
        *slot &= !bit;
        // A nearly full ring can immediately reuse the returned slot without scanning.
        self.next_word = buf_id.0 / 64;
        Ok(())
    }

    /// Verifies that every leased Rx buffer has been returned to the ring (`outstanding == 0`).
    #[inline]
    pub fn verify_drained(&self) -> Result<(), LeaseError> {
        self.verify_drained_with(NoPlant)
    }

    /// Verifies ring drain through the [`Planted`] seam for planted-bug controls.
    #[inline]
    pub fn verify_drained_with<P: Planted<LeasePlant>>(&self, plant: P) -> Result<(), LeaseError> {
        if !plant.has(LeasePlant::SkipLeakCheck) && self.outstanding != 0 {
            return Err(LeaseError::LeakedLeases { outstanding: self.outstanding });
        }
        Ok(())
    }
}

impl<'io, const WORDS: usize> Handler<ReturnBuf<'io>> for BufferRing<'io, WORDS> {
    type Error = LeaseError;

    fn discard(&mut self, #[blaze::consumes] request: ReturnBuf<'io>) -> Result<(), Self::Error> {
        // Unlike perform, discard has no answer channel for a rejected return.
        self.release(request)
    }

    fn perform<Out>(
        &mut self,
        request: ReturnBuf<'io>,
        deliver: impl FnOnce(Perform<Result<(), LeaseError>>) -> Out,
    ) -> Result<Out, Self::Error> {
        let res = self.release(request);
        Ok(deliver(Perform::Answered(res)))
    }
}

#[cfg(test)]
#[test]
fn partial_word_wraps_to_an_earlier_free_slot() {
    use crate::must_ok;

    with_brand(|brand| {
        let mut ring = must_ok(BufferRing::<2>::with_words(RingGroupId(1), 65, brand));
        ring.next_word = 1;
        let last = must_ok(ring.acquire_for_rx(1));
        let first = must_ok(ring.acquire_for_rx(1));
        assert_eq!(last.buf_id(), RingBufId(64));
        assert_eq!(first.buf_id(), RingBufId(0));
        assert_eq!(ring.available(), 63);
        must_ok(ring.release(first.into_return()));
        must_ok(ring.release(last.into_return()));
        assert_eq!(ring.available(), 65);
    });
}
