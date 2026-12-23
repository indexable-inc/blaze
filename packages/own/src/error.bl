use core::{alloc::Layout, fmt};

use crate::alloc_ref::Describe;

/// Why memory for an owning type could not be had. Each names the type it was for, so the
/// message says what wanted the memory (rule 19).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AllocFailure {
    /// The size asked for does not fit `isize::MAX` bytes: `len` elements and `additional`
    /// more of `what`.
    CapacityOverflow { what: &'static str, len: usize, additional: usize },
    /// The allocator refused `layout`.
    Refused { what: &'static str, layout: Layout },
}

/// Byte count of the refused layout, or the saturated request when it overflowed.
pub fn allocation_bytes<T>(error: AllocFailure) -> usize {
    match error {
        AllocFailure::Refused { layout, .. } => layout.size(),
        AllocFailure::CapacityOverflow { len, additional, .. } => {
            len.saturating_add(additional).saturating_mul(size_of::<T>())
        }
    }
}

impl AllocFailure {
    /// The type the memory was for.
    pub fn what(&self) -> &'static str {
        match *self {
            AllocFailure::CapacityOverflow { what, .. } | AllocFailure::Refused { what, .. } => {
                what
            }
        }
    }
}

impl fmt::Display for AllocFailure {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AllocFailure::CapacityOverflow { what, len, additional } => write!(
                f,
                "{len} + {additional} elements of `{what}` overflow the largest size an allocation may have (isize::MAX bytes)"
            ),
            AllocFailure::Refused { what, layout } => write!(
                f,
                "the allocator refused {} bytes aligned to {} for `{what}`",
                layout.size(),
                layout.align()
            ),
        }
    }
}

impl core::error::Error for AllocFailure {}

/// Stops with `failure`: what an infallible allocation does when memory cannot be had, as
/// `blaze_mem`'s allocators do. A panic fails the job that asked (rule 20).
#[cold]
#[inline(never)]
#[track_caller]
#[blaze::pure(trusted = "formatting AllocFailure in panic! never blocks, suspends, or mutates ambient state")]
pub(crate) fn fail(failure: AllocFailure) -> ! {
    panic!("blaze_own: {failure}")
}

/// [`fail`], naming the allocator that refused when it says why ([`Describe::refusal`]): its
/// name, where it was made, its bound, what it held and wanted, and the parent its bound is a
/// share of. The infallible form of every growth whose allocator is at hand.
#[cold]
#[inline(never)]
#[track_caller]
#[blaze::pure(trusted = "Describe::refusal only reads allocator refusal metadata before panicking; never blocks, suspends, or mutates ambient state")]
pub(crate) fn fail_in<A: core::alloc::Allocator + ?Sized>(failure: AllocFailure, alloc: &A) -> ! {
    match Describe::refusal(alloc) {
        Some(full) => panic!("blaze_own: {failure}: {full}"),
        None => panic!("blaze_own: {failure}"),
    }
}

/// Stops the process when a type reaches its supported reference count limit.
/// Some callers have already incremented the count, so unwinding alone could
/// leave it wrong. The guard panics during unwinding to force an abort.
#[cold]
#[inline(never)]
pub(crate) fn abort_count_overflow(what: &'static str) -> ! {
    // A hand-written guard: it must panic in its drop, which `DropGuard`'s closure could do
    // too, but a type named for what it does reads as what it is.
    struct AbortOnUnwind(&'static str);
    impl Drop for AbortOnUnwind {
        fn drop(&mut self) {
            panic!("blaze_own: aborting at the reference count limit for `{}`", self.0);
        }
    }
    let _abort = AbortOnUnwind(what);
    panic!("blaze_own: reached the supported reference count limit for `{what}`")
}

/// The most owners a count holds before [`abort_count_overflow`]: std's bound, so the count can
/// never wrap even with every thread racing past it at once.
pub(crate) const MOST_COUNT: usize = usize::MAX >> 1;
