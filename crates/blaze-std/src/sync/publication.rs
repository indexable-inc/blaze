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

macro_rules! published {
    ($name:ident, $atomic:ident, $value:ty) => {
        /// A replaceable scalar. A reader that observes a release also sees
        /// the writes that preceded it.
        #[derive(Default)]
        pub struct $name($atomic);

        impl $name {
            pub const fn new(value: $value) -> Self {
                Self($atomic::new(value))
            }

            /// Acquire the current value.
            pub fn load(&self) -> $value {
                self.0.load(Ordering::Acquire)
            }

            /// Publish a value with release ordering.
            pub fn store(&self, value: $value) {
                self.0.store(value, Ordering::Release);
            }

            /// Publish the replacement and acquire the old value.
            pub fn swap(&self, value: $value) -> $value {
                self.0.swap(value, Ordering::AcqRel)
            }

            /// Acquire the observed value on either outcome. Publish only on success.
            pub fn compare_exchange(&self, current: $value, new: $value) -> Result<$value, $value> {
                self.0.compare_exchange(current, new, Ordering::AcqRel, Ordering::Acquire)
            }
        }

        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.debug_tuple(stringify!($name)).field(&self.load()).finish()
            }
        }
    };
}

published!(PublishedUsize, AtomicUsize, usize);
published!(PublishedU64, AtomicU64, u64);
published!(PublishedBool, AtomicBool, bool);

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
        macro_rules! exercise {
            ($name:ident, $initial:expr, $other:expr) => {{
                let value = $name::new($initial);
                assert_eq!(value.load(), $initial);
                value.store($other);
                assert_eq!(value.load(), $other);
                assert_eq!(value.swap($initial), $other);
                assert_eq!(value.compare_exchange($other, $other), Err($initial));
                assert_eq!(value.compare_exchange($initial, $other), Ok($initial));
                assert_eq!(value.load(), $other);
            }};
        }

        exercise!(PublishedUsize, usize::MAX, 12);
        exercise!(PublishedU64, 42, u64::MAX);
        exercise!(PublishedBool, true, false);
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
