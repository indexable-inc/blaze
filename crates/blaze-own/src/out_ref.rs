//! Zero-cost `#![no_std]` output references ([`OutRef`], [`OutSlice`]) and unwind-safe
//! prefix-initialization guard ([`InitGuard`]).
//!
//! These types are the library counterparts to blaze's `&out T` and `&out [T]` definite-init
//! flow types (`blaze-ty::out_ref_ty`, `blaze-typeck::rules::out_init`):
//!
//! - [`OutRef<'a, T>`] wraps `&'a mut MaybeUninit<T>` and consumes itself on [`OutRef::write`],
//!   returning `&'a mut T` without exposing raw pointers or allowing double-initialization.
//! - [`InitGuard<'a, T>`] tracks an initialized prefix `[0..initialized]` of `&'a mut [MaybeUninit<T>]`,
//!   dropping `[0..initialized]` if dropped or unwound before [`InitGuard::finish`] /
//!   [`InitGuard::finish_prefix`] transfers ownership to `&'a mut [T]`.
//! - [`OutSlice<'a, T>`] layers a write-only slice builder over [`InitGuard<'a, T>`], refusing
//!   partial completion with [`PartialInitError`] while dropping the already-written prefix so
//!   nothing leaks and nothing is double-dropped.

use core::{
    fmt,
    mem::{self, MaybeUninit},
    ptr, slice,
};

/// Error returned by [`OutSlice::finish`] and [`InitGuard::finish`] when fewer than `capacity`
/// elements were initialized.
///
/// The already-initialized prefix `[0..initialized]` has been dropped before this error is
/// returned.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct PartialInitError {
    /// Number of prefix elements that had been initialized (and subsequently dropped).
    pub initialized: usize,
    /// Total number of elements required by the target slice.
    pub capacity: usize,
}

impl fmt::Display for PartialInitError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "partial slice initialization: initialized {} of {} elements",
            self.initialized, self.capacity
        )
    }
}

/// Zero-cost linear write-only reference to a single uninitialized `T` (`&out T`).
///
/// Consuming `self` via [`OutRef::write`] guarantees single initialization and yields `&'a mut T`
/// with zero `unsafe` code.
#[repr(transparent)]
pub struct OutRef<'a, T> {
    slot: &'a mut MaybeUninit<T>,
}

impl<'a, T> OutRef<'a, T> {
    /// Wraps an uninitialized `MaybeUninit<T>` slot as an [`OutRef`].
    #[inline]
    pub fn from_uninit(slot: &'a mut MaybeUninit<T>) -> Self {
        Self { slot }
    }

    /// Initializes the slot with `val`, consuming `self` so it cannot be initialized twice,
    /// and returns a mutable reference to the initialized value.
    #[inline]
    pub fn write(self, val: T) -> &'a mut T {
        self.slot.write(val)
    }

    /// Computes a value with `make` and writes it into the slot, returning `&'a mut T`.
    #[inline]
    pub fn write_with(self, make: impl FnOnce() -> T) -> &'a mut T {
        self.slot.write(make())
    }

    /// Writes a copy of `val` into the slot, returning `&'a mut T`.
    #[inline]
    pub fn write_copy(self, val: &T) -> &'a mut T
    where
        T: Copy,
    {
        self.slot.write(*val)
    }

    /// Returns the underlying uninitialized slot without writing to it.
    #[inline]
    pub fn into_uninit(self) -> &'a mut MaybeUninit<T> {
        self.slot
    }
}

/// Unwind-safe prefix initialization guard over `&'a mut [MaybeUninit<T>]`.
///
/// Maintains the invariant that `buf[..initialized]` is initialized and `initialized <= buf.len()`.
/// If dropped early (for example during stack unwinding on panic or error propagation), [`Drop`]
/// drops every element in `buf[..initialized]` exactly once. Calling [`InitGuard::finish`] or
/// [`InitGuard::finish_prefix`] disarms the guard and transfers ownership to `&'a mut [T]` with
/// zero leaks and zero double-drops.
pub struct InitGuard<'a, T> {
    buf: &'a mut [MaybeUninit<T>],
    initialized: usize,
}

impl<'a, T> InitGuard<'a, T> {
    /// Creates a guard over `buf` with an initially empty initialized prefix (`0`).
    #[inline]
    pub fn new(buf: &'a mut [MaybeUninit<T>]) -> Self {
        Self { buf, initialized: 0 }
    }

    /// Total capacity of the backing uninitialized slice.
    #[inline]
    pub fn len(&self) -> usize {
        self.buf.len()
    }

    /// Returns `true` iff the backing slice has length 0.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.buf.is_empty()
    }

    /// Number of initialized elements in the prefix `[0..initialized]`.
    #[inline]
    pub fn initialized(&self) -> usize {
        self.initialized
    }

    /// Number of uninitialized slots remaining in `[initialized..len]`.
    #[inline]
    pub fn remaining(&self) -> usize {
        self.buf.len() - self.initialized
    }

    /// Returns `true` iff every slot in the backing slice is initialized.
    #[inline]
    pub fn is_full(&self) -> bool {
        self.initialized == self.buf.len()
    }

    /// Initializes the next slot with `val`, extending the initialized prefix by 1.
    ///
    /// Returns `Err(val)` without modifying the guard if all slots are already initialized.
    #[inline]
    pub fn push(&mut self, val: T) -> Result<&mut T, T> {
        let idx = self.initialized;
        let Some(slot) = self.buf.get_mut(idx) else {
            return Err(val);
        };
        let written = OutRef::from_uninit(slot).write(val);
        self.initialized = idx + 1;
        Ok(written)
    }

    /// Shared view of the already-initialized prefix `[0..initialized]`.
    #[inline]
    pub fn as_init(&self) -> &[T] {
        // SAFETY: `InitGuard` maintains the invariant that `self.buf[..self.initialized]`
        // consists of initialized `T` values and `self.initialized <= self.buf.len()`.
        unsafe { slice::from_raw_parts(self.buf.as_ptr().cast::<T>(), self.initialized) }
    }

    /// Exclusive view of the already-initialized prefix `[0..initialized]`.
    #[inline]
    pub fn as_init_mut(&mut self) -> &mut [T] {
        // SAFETY: `InitGuard` maintains the invariant that `self.buf[..self.initialized]`
        // consists of initialized `T` values and `&mut self` grants exclusive access.
        unsafe { slice::from_raw_parts_mut(self.buf.as_mut_ptr().cast::<T>(), self.initialized) }
    }

    /// Transfers ownership of the fully initialized slice to `&'a mut [T]`.
    ///
    /// If fewer than `self.len()` elements were initialized, drops the initialized prefix
    /// `[0..initialized]` and returns `Err(PartialInitError)`.
    #[inline]
    pub fn finish(self) -> Result<&'a mut [T], PartialInitError> {
        let capacity = self.buf.len();
        if self.initialized != capacity {
            return Err(PartialInitError { initialized: self.initialized, capacity });
        }
        Ok(self.finish_prefix())
    }

    /// Disarms the guard and returns `&'a mut [T]` covering the initialized prefix
    /// `[0..initialized]`, leaving any trailing slots uninitialized.
    #[inline]
    pub fn finish_prefix(mut self) -> &'a mut [T] {
        let len = self.initialized;
        self.initialized = 0;
        let buf: &'a mut [MaybeUninit<T>] = mem::take(&mut self.buf);
        // SAFETY: `buf[..len]` was initialized via `push` (`len <= buf.len()`); `self.initialized`
        // is now `0` and `self.buf` is empty, so `Drop` is a no-op and ownership transfers cleanly
        // to the returned `&'a mut [T]` with the original `'a` provenance preserved.
        unsafe { slice::from_raw_parts_mut(buf.as_mut_ptr().cast::<T>(), len) }
    }
}

impl<T> Drop for InitGuard<'_, T> {
    fn drop(&mut self) {
        let n = self.initialized;
        if n == 0 {
            return;
        }
        self.initialized = 0;
        let ptr = self.buf.as_mut_ptr().cast::<T>();
        // SAFETY: `self.buf[..n]` was initialized via `push` (`n <= self.buf.len()`) and
        // `self.initialized` is reset to `0`, so each initialized element is dropped once.
        unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(ptr, n)) };
    }
}

/// Zero-cost write-only output slice (`&out [T]`) backed by an unwind-safe [`InitGuard`].
///
/// Elements are written sequentially via [`OutSlice::push_init`], [`OutSlice::fill_with`], or
/// [`OutSlice::try_fill_with`]. On panic, early error, or incomplete [`OutSlice::finish`], the
/// initialized prefix `[0..initialized]` is dropped automatically with zero leaks and zero
/// double-drops.
#[repr(transparent)]
pub struct OutSlice<'a, T> {
    guard: InitGuard<'a, T>,
}

impl<'a, T> OutSlice<'a, T> {
    /// Wraps an uninitialized slice as an [`OutSlice`].
    #[inline]
    pub fn from_uninit_slice(buf: &'a mut [MaybeUninit<T>]) -> Self {
        Self { guard: InitGuard::new(buf) }
    }

    /// Total number of slots in the backing slice.
    #[inline]
    pub fn len(&self) -> usize {
        self.guard.len()
    }

    /// Returns `true` iff the backing slice has length 0.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.guard.is_empty()
    }

    /// Number of prefix elements initialized so far.
    #[inline]
    pub fn initialized(&self) -> usize {
        self.guard.initialized()
    }

    /// Number of uninitialized slots remaining.
    #[inline]
    pub fn remaining(&self) -> usize {
        self.guard.remaining()
    }

    /// Returns `true` iff all slots have been initialized.
    #[inline]
    pub fn is_full(&self) -> bool {
        self.guard.is_full()
    }

    /// Shared view of the initialized prefix.
    #[inline]
    pub fn as_init(&self) -> &[T] {
        self.guard.as_init()
    }

    /// Exclusive view of the initialized prefix.
    #[inline]
    pub fn as_init_mut(&mut self) -> &mut [T] {
        self.guard.as_init_mut()
    }

    /// Appends one initialized element to the prefix, returning `Err(val)` if already full.
    #[inline]
    pub fn push_init(&mut self, val: T) -> Result<&mut T, T> {
        self.guard.push(val)
    }

    /// Initializes every remaining slot `i` using `make(i)` and returns the fully initialized
    /// slice `&'a mut [T]`.
    ///
    /// If `make` panics, the underlying [`InitGuard`] drops the already-initialized prefix
    /// `[0..i]` during unwinding.
    #[inline]
    pub fn fill_with(mut self, mut make: impl FnMut(usize) -> T) -> &'a mut [T] {
        while !self.guard.is_full() {
            let idx = self.guard.initialized();
            let val = make(idx);
            let written = self.guard.push(val).is_ok();
            debug_assert!(written, "the loop reserved an uninitialized slot");
        }
        // A captured destructor can unwind. Keep the initialized prefix guarded until then.
        drop(make);
        self.guard.finish_prefix()
    }

    /// Fallibly initializes every remaining slot `i` using `make(i)`.
    ///
    /// If `make` returns `Err(e)` or panics, the underlying [`InitGuard`] drops the
    /// already-initialized prefix `[0..i]`.
    #[inline]
    pub fn try_fill_with<E>(
        mut self,
        mut make: impl FnMut(usize) -> Result<T, E>,
    ) -> Result<&'a mut [T], E> {
        while !self.guard.is_full() {
            let idx = self.guard.initialized();
            let val = make(idx)?;
            let written = self.guard.push(val).is_ok();
            debug_assert!(written, "the loop reserved an uninitialized slot");
        }
        // As in fill_with, release captures before transferring ownership.
        drop(make);
        Ok(self.guard.finish_prefix())
    }

    /// Finalizes the output slice into `&'a mut [T]` if every slot has been initialized.
    ///
    /// Otherwise drops the initialized prefix and returns [`PartialInitError`].
    #[inline]
    pub fn finish(self) -> Result<&'a mut [T], PartialInitError> {
        self.guard.finish()
    }

    /// Finalizes the initialized prefix `[0..initialized]` into `&'a mut [T]`, leaving any
    /// remaining tail slots uninitialized.
    #[inline]
    pub fn finish_prefix(self) -> &'a mut [T] {
        self.guard.finish_prefix()
    }

    /// Unwraps the underlying [`InitGuard`].
    #[inline]
    pub fn into_guard(self) -> InitGuard<'a, T> {
        self.guard
    }
}

#[cfg(test)]
mod tests {
    use core::cell::Cell;
    use core::mem::{MaybeUninit, size_of};
    use core::ptr;
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::sync::atomic::{AtomicUsize, Ordering};

    use super::{InitGuard, OutRef, OutSlice, PartialInitError};

    struct Counted<'a> {
        id: usize,
        drops: &'a Cell<usize>,
    }

    impl Drop for Counted<'_> {
        fn drop(&mut self) {
            self.drops.set(self.drops.get() + 1);
        }
    }

    struct AtomicCounted<'a> {
        id: usize,
        drops: &'a AtomicUsize,
    }

    impl Drop for AtomicCounted<'_> {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::Relaxed);
        }
    }

    #[test]
    fn out_ref_is_zero_cost_and_writes_once() {
        assert_eq!(size_of::<OutRef<'_, u64>>(), size_of::<&mut u64>());
        let drops = Cell::new(0);
        let mut slot: MaybeUninit<Counted<'_>> = MaybeUninit::uninit();
        let written: &mut Counted<'_> =
            OutRef::from_uninit(&mut slot).write(Counted { id: 42, drops: &drops });
        assert_eq!(written.id, 42);
        assert_eq!(drops.get(), 0);
        // SAFETY: `slot` was initialized by `OutRef::write` above and is not read after.
        unsafe { ptr::drop_in_place(slot.as_mut_ptr()) };
        assert_eq!(drops.get(), 1);
    }

    #[test]
    fn out_slice_push_init_and_finish_succeeds_without_double_drop() {
        let drops = Cell::new(0);
        let mut storage: [MaybeUninit<Counted<'_>>; 4] = [const { MaybeUninit::uninit() }; 4];
        let mut out = OutSlice::from_uninit_slice(&mut storage);
        assert_eq!(out.len(), 4);
        assert_eq!(out.initialized(), 0);
        assert_eq!(out.remaining(), 4);

        for i in 0..4 {
            let pushed = out.push_init(Counted { id: i * 10, drops: &drops });
            assert!(pushed.is_ok());
        }
        assert!(out.is_full());
        // Pushing past capacity returns `Err(val)` without dropping already-initialized items.
        let overflow = out.push_init(Counted { id: 999, drops: &drops });
        assert!(overflow.is_err());
        drop(overflow);
        assert_eq!(drops.get(), 1);

        let Ok(init) = out.finish() else {
            panic!("expected full OutSlice::finish to succeed");
        };
        assert_eq!(init.len(), 4);
        assert_eq!(init[0].id, 0);
        assert_eq!(init[3].id, 30);
        // Nothing inside `init` was dropped by `finish`.
        assert_eq!(drops.get(), 1);

        // SAFETY: `init` owns the 4 initialized elements in `storage`; drop them once here.
        unsafe { ptr::drop_in_place(ptr::from_mut(init)) };
        assert_eq!(drops.get(), 5);
    }

    #[test]
    fn out_slice_partial_finish_drops_initialized_prefix_and_returns_error() {
        let drops = Cell::new(0);
        let mut storage: [MaybeUninit<Counted<'_>>; 5] = [const { MaybeUninit::uninit() }; 5];
        let mut out = OutSlice::from_uninit_slice(&mut storage);
        assert!(out.push_init(Counted { id: 1, drops: &drops }).is_ok());
        assert!(out.push_init(Counted { id: 2, drops: &drops }).is_ok());
        assert_eq!(drops.get(), 0);

        let res = out.finish();
        assert_eq!(res.err(), Some(PartialInitError { initialized: 2, capacity: 5 }));
        // Exactly the 2 initialized prefix items were dropped; the 3 uninit slots were untouched.
        assert_eq!(drops.get(), 2);
    }

    #[test]
    fn init_guard_and_out_slice_drop_exact_prefix_on_panic_unwind() {
        let drops = AtomicUsize::new(0);
        let mut storage: [MaybeUninit<AtomicCounted<'_>>; 8] =
            [const { MaybeUninit::uninit() }; 8];

        let panicked = catch_unwind(AssertUnwindSafe(|| {
            let out = OutSlice::from_uninit_slice(&mut storage);
            let _ = out.fill_with(|i| {
                if i == 3 {
                    panic!("intentional unwind at element 3");
                }
                AtomicCounted { id: i, drops: &drops }
            });
        }));
        assert!(panicked.is_err());
        // Elements 0, 1, 2 were initialized before panic -> all 3 dropped, 3..8 never dropped!
        assert_eq!(drops.load(Ordering::Relaxed), 3);

        // Now verify `InitGuard` directly on panic unwind after partial pushes.
        let drops2 = AtomicUsize::new(0);
        let mut storage2: [MaybeUninit<AtomicCounted<'_>>; 6] =
            [const { MaybeUninit::uninit() }; 6];
        let panicked2 = catch_unwind(AssertUnwindSafe(|| {
            let mut guard = InitGuard::new(&mut storage2);
            let _ = guard.push(AtomicCounted { id: 10, drops: &drops2 });
            let _ = guard.push(AtomicCounted { id: 11, drops: &drops2 });
            let _ = guard.push(AtomicCounted { id: 12, drops: &drops2 });
            let _ = guard.push(AtomicCounted { id: 13, drops: &drops2 });
            assert_eq!(guard.as_init().len(), 4);
            assert_eq!(guard.as_init()[0].id, 10);
            panic!("unwind with 4 initialized items");
        }));
        assert!(panicked2.is_err());
        assert_eq!(drops2.load(Ordering::Relaxed), 4);
    }

    #[test]
    fn out_slice_keeps_prefix_guarded_while_dropping_generator() {
        struct PanicOnDrop;
        impl Drop for PanicOnDrop {
            fn drop(&mut self) {
                panic!("generator dropped");
            }
        }

        for fallible in [false, true] {
            let drops = Cell::new(0);
            let mut storage = [const { MaybeUninit::uninit() }; 2];
            let panicked = catch_unwind(AssertUnwindSafe(|| {
                let out = OutSlice::from_uninit_slice(&mut storage);
                let capture = PanicOnDrop;
                let drops = &drops;
                let make = move |id| {
                    core::hint::black_box(&capture);
                    Counted { id, drops }
                };
                if fallible {
                    let _ = out.try_fill_with::<()>(move |id| Ok(make(id)));
                } else {
                    let _ = out.fill_with(make);
                }
            }));
            assert!(panicked.is_err());
            assert_eq!(drops.get(), 2);
        }
    }

    #[test]
    fn out_slice_try_fill_with_drops_prefix_on_err_and_keeps_all_on_ok() {
        let drops = Cell::new(0);
        let mut storage: [MaybeUninit<Counted<'_>>; 4] = [const { MaybeUninit::uninit() }; 4];
        let err = OutSlice::from_uninit_slice(&mut storage).try_fill_with(|i| {
            if i == 2 {
                Err("stop at 2")
            } else {
                Ok(Counted { id: i, drops: &drops })
            }
        });
        assert_eq!(err.err(), Some("stop at 2"));
        assert_eq!(drops.get(), 2);

        let drops_ok = Cell::new(0);
        let mut storage_ok: [MaybeUninit<Counted<'_>>; 3] = [const { MaybeUninit::uninit() }; 3];
        let ok = OutSlice::from_uninit_slice(&mut storage_ok).try_fill_with::<()>(|i| {
            Ok(Counted { id: i + 100, drops: &drops_ok })
        });
        let Ok(slice) = ok else {
            panic!("expected Ok slice");
        };
        assert_eq!(slice.len(), 3);
        assert_eq!(slice[2].id, 102);
        assert_eq!(drops_ok.get(), 0);
        // SAFETY: `slice` owns all 3 initialized elements in `storage_ok`.
        unsafe { ptr::drop_in_place(ptr::from_mut(slice)) };
        assert_eq!(drops_ok.get(), 3);
    }
}
