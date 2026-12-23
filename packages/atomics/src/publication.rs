//! Replaceable publication values and saturating statistics.
//!
//! Any writer can replace a published scalar. Use [`super::Flag`] for a one-way
//! signal, [`super::PublishOnce`] for a single assignment and [`super::Seq`] for
//! successive versions. [`super::Counter`] can wrap or reset. [`MonotonicCounter`]
//! saturates and has no reset operation.

#![forbid(unsafe_code)]

use core::fmt;
#[cfg(blaze_check)]
use blaze_check::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
#[cfg(not(blaze_check))]
use core::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};

/// Replaceable `usize` with acquire reads and release writes.
#[derive(Default)]
pub struct PublishedUsize(AtomicUsize);

impl PublishedUsize {
    pub const fn new(value: usize) -> Self {
        Self(AtomicUsize::new(value))
    }

    pub fn load(&self) -> usize {
        self.0.load(Ordering::Acquire)
    }

    pub fn store(&self, value: usize) {
        self.0.store(value, Ordering::Release);
    }

    /// Publish the replacement and acquire the old value.
    pub fn swap(&self, value: usize) -> usize {
        self.0.swap(value, Ordering::AcqRel)
    }

    /// Acquire the observed value on either outcome. Publish only on success.
    pub fn compare_exchange(&self, current: usize, new: usize) -> Result<usize, usize> {
        self.0.compare_exchange(current, new, Ordering::AcqRel, Ordering::Acquire)
    }
}

impl fmt::Debug for PublishedUsize {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("PublishedUsize").field(&self.load()).finish()
    }
}

/// Replaceable `u64` with acquire reads and release writes.
#[derive(Default)]
pub struct PublishedU64(AtomicU64);

impl PublishedU64 {
    pub const fn new(value: u64) -> Self {
        Self(AtomicU64::new(value))
    }

    pub fn load(&self) -> u64 {
        self.0.load(Ordering::Acquire)
    }

    pub fn store(&self, value: u64) {
        self.0.store(value, Ordering::Release);
    }

    /// Publish the replacement and acquire the old value.
    pub fn swap(&self, value: u64) -> u64 {
        self.0.swap(value, Ordering::AcqRel)
    }

    /// Acquire the observed value on either outcome. Publish only on success.
    pub fn compare_exchange(&self, current: u64, new: u64) -> Result<u64, u64> {
        self.0.compare_exchange(current, new, Ordering::AcqRel, Ordering::Acquire)
    }
}

impl fmt::Debug for PublishedU64 {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("PublishedU64").field(&self.load()).finish()
    }
}

/// Replaceable `bool` with acquire reads and release writes.
#[derive(Default)]
pub struct PublishedBool(AtomicBool);

impl PublishedBool {
    pub const fn new(value: bool) -> Self {
        Self(AtomicBool::new(value))
    }

    pub fn load(&self) -> bool {
        self.0.load(Ordering::Acquire)
    }

    pub fn store(&self, value: bool) {
        self.0.store(value, Ordering::Release);
    }

    /// Publish the replacement and acquire the old value.
    pub fn swap(&self, value: bool) -> bool {
        self.0.swap(value, Ordering::AcqRel)
    }

    /// Acquire the observed value on either outcome. Publish only on success.
    pub fn compare_exchange(&self, current: bool, new: bool) -> Result<bool, bool> {
        self.0.compare_exchange(current, new, Ordering::AcqRel, Ordering::Acquire)
    }
}

impl fmt::Debug for PublishedBool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("PublishedBool").field(&self.load()).finish()
    }
}

/// Saturating statistics only. Relaxed operations publish no other writes.
#[derive(Debug, Default)]
pub struct MonotonicCounter(AtomicU64);

impl MonotonicCounter {
    pub const fn new(value: u64) -> Self {
        Self(AtomicU64::new(value))
    }

    pub const fn zero() -> Self {
        Self::new(0)
    }

    pub fn get(&self) -> u64 {
        self.0.load(Ordering::Relaxed)
    }

    /// Increment and return the new total, capped at `u64::MAX`.
    pub fn inc(&self) -> u64 {
        self.add(1)
    }

    /// Add `delta` and return the new total, capped at `u64::MAX`.
    pub fn add(&self, delta: u64) -> u64 {
        let mut current = self.get();
        loop {
            let next = current.saturating_add(delta);
            if next == current {
                return current;
            }
            match self.0.compare_exchange_weak(current, next, Ordering::Relaxed, Ordering::Relaxed) {
                Ok(_) => return next,
                Err(observed) => current = observed,
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn publication_returns_the_observed_value_even_on_mismatch() {
        let value = PublishedUsize::new(usize::MAX);
        assert_eq!(value.load(), usize::MAX);
        value.store(12);
        assert_eq!(value.load(), 12);
        assert_eq!(value.swap(usize::MAX), 12);
        assert_eq!(value.compare_exchange(12, 12), Err(usize::MAX));
        assert_eq!(value.compare_exchange(usize::MAX, 12), Ok(usize::MAX));
        assert_eq!(value.load(), 12);

        let value = PublishedU64::new(42);
        assert_eq!(value.load(), 42);
        value.store(u64::MAX);
        assert_eq!(value.load(), u64::MAX);
        assert_eq!(value.swap(42), u64::MAX);
        assert_eq!(value.compare_exchange(u64::MAX, u64::MAX), Err(42));
        assert_eq!(value.compare_exchange(42, u64::MAX), Ok(42));
        assert_eq!(value.load(), u64::MAX);

        let value = PublishedBool::new(true);
        assert!(value.load());
        value.store(false);
        assert!(!value.load());
        assert!(!value.swap(true));
        assert_eq!(value.compare_exchange(false, false), Err(true));
        assert_eq!(value.compare_exchange(true, false), Ok(true));
        assert!(!value.load());

        assert_eq!(PublishedUsize::default().load(), 0);
        assert_eq!(PublishedU64::default().load(), 0);
        assert!(!PublishedBool::default().load());
    }

    #[test]
    fn statistics_return_the_updated_total() {
        let count = MonotonicCounter::zero();
        assert_eq!(count.get(), 0);
        assert_eq!(count.inc(), 1);
        assert_eq!(count.add(41), 42);
        assert_eq!(count.add(0), 42);
        assert_eq!(count.get(), 42);
        assert_eq!(MonotonicCounter::default().get(), 0);
    }

    #[test]
    fn statistics_saturate_at_and_across_the_limit() {
        let count = MonotonicCounter::new(u64::MAX - 1);
        assert_eq!(count.inc(), u64::MAX);
        assert_eq!(count.inc(), u64::MAX);
        assert_eq!(count.add(100), u64::MAX);
        assert_eq!(count.get(), u64::MAX);
        let jump = MonotonicCounter::new(1);
        assert_eq!(jump.add(u64::MAX), u64::MAX);
        assert_eq!(jump.get(), u64::MAX);
    }

    #[cfg(blaze_check)]
    mod model {
        use blaze_check::{Builder, Strategy, sync::Arc, thread};

        use super::{AtomicUsize, MonotonicCounter, Ordering, PublishedBool};

        fn explore(race: impl Fn() + 'static) {
            let searched = Builder::new().search(Strategy::Dpor, race).expect("the search runs");
            assert!(searched.found.is_none(), "{:?}", searched.found);
            assert!(searched.executions > 1, "the model explored no interleavings");
        }

        #[test]
        fn model_acquiring_ready_observes_the_payload() {
            explore(|| {
                let payload = Arc::new(AtomicUsize::new(0));
                let ready = Arc::new(PublishedBool::new(false));
                let writer = {
                    let payload = Arc::clone(&payload);
                    let ready = Arc::clone(&ready);
                    thread::spawn(move || {
                        payload.store(42, Ordering::Relaxed);
                        ready.store(true);
                    })
                };
                // Read before joining so only the ready signal orders the payload.
                if ready.load() {
                    assert_eq!(payload.load(Ordering::Relaxed), 42);
                }
                writer.join().expect("the writer ends");
            });
        }

        #[test]
        fn model_racing_increments_reach_saturation_without_lost_updates() {
            explore(|| {
                let count = Arc::new(MonotonicCounter::new(u64::MAX - 2));
                let other = {
                    let count = Arc::clone(&count);
                    thread::spawn(move || count.inc())
                };
                let mine = count.inc();
                let theirs = other.join().expect("the other increment ends");
                assert_eq!(mine.min(theirs), u64::MAX - 1);
                assert_eq!(mine.max(theirs), u64::MAX);
                assert_eq!(count.get(), u64::MAX);
                assert_eq!(count.inc(), u64::MAX);
            });
        }
    }
}
