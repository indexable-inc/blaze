//! [`RawBuf`]: room for `capacity` values of `T` in an allocator, none of them initialized. The
//! one place a buffer of `T` is allocated, grown, shrunk and freed; [`Vec`](crate::Vec) and
//! [`VecDeque`](crate::VecDeque) keep which slots hold values.

use core::{
    alloc::{Allocator, Layout},
    any::type_name,
    marker::PhantomData,
    mem::{ManuallyDrop, size_of},
    ptr::{self, NonNull},
};

use crate::error::{AllocFailure, fail_in};

/// Room for `capacity` values of `T` in `A`, uninitialized.
///
/// # Invariants
///
/// - `T` sized 0: `cap` is `usize::MAX` and nothing is ever allocated; `ptr` is dangling,
///   aligned.
/// - `cap` 0: `ptr` is dangling, aligned, and nothing is allocated.
/// - Otherwise `ptr` is a block `alloc` returned for `Layout::array::<T>(cap)` (at least that
///   size; the excess is not used), which this value frees when dropped.
///
/// Dropping it frees the block and drops no `T`: which slots hold values is the owner's to know.
pub struct RawBuf<T, A: Allocator> {
    ptr: NonNull<T>,
    cap: usize,
    alloc: A,
    /// Owns `T`s, for drop check (the owner's `#[may_dangle]` relies on it).
    _owns: PhantomData<T>,
}

// SAFETY: the buffer is uniquely owned, as a `Vec`'s is: sending it sends the values the owner
// keeps in it (`T: Send`) and the allocator that frees it (`A: Send`).
unsafe impl<T: Send, A: Allocator + Send> Send for RawBuf<T, A> {}
// SAFETY: a shared `&RawBuf` hands out only `*mut T` that the owner turns into `&T` for shared
// access (`T: Sync`) and `&A` (`A: Sync`).
unsafe impl<T: Sync, A: Allocator + Sync> Sync for RawBuf<T, A> {}

#[inline(always)]
pub(crate) const fn is_zst<T>() -> bool {
    size_of::<T>() == 0
}

/// Clamp speculative growth, leaving an oversized request for Layout::array to reject.
/// Each element's size is a multiple of its alignment, so no extra padding is needed.
#[inline(always)]
pub(crate) fn growth_capacity<T>(cap: usize, required: usize) -> usize {
    let minimum = if size_of::<T>() == 1 {
        8
    } else if size_of::<T>() <= 1024 {
        4
    } else {
        1
    };
    let limit = (isize::MAX as usize) / size_of::<T>().max(1);
    cap.saturating_mul(2).max(minimum).min(limit).max(required)
}

impl<T, A: Allocator> RawBuf<T, A> {
    /// No room; allocates nothing.
    #[inline]
    pub const fn new_in(alloc: A) -> RawBuf<T, A> {
        RawBuf {
            ptr: NonNull::dangling(),
            cap: if is_zst::<T>() { usize::MAX } else { 0 },
            alloc,
            _owns: PhantomData,
        }
    }

    /// Room for at least `capacity` values.
    pub fn try_with_capacity_in(capacity: usize, alloc: A) -> Result<RawBuf<T, A>, AllocFailure> {
        let mut buf = RawBuf::new_in(alloc);
        buf.try_reserve_exact(0, capacity)?;
        Ok(buf)
    }

    /// Room for at least `capacity` values; panics with the [`AllocFailure`] and the allocator's
    /// own account of it (`Describe::refusal`) when there is none.
    pub fn with_capacity_in(capacity: usize, alloc: A) -> RawBuf<T, A> {
        let mut buf = RawBuf::new_in(alloc);
        match buf.try_reserve_exact(0, capacity) {
            Ok(()) => buf,
            Err(failure) => fail_in(failure, &buf.alloc),
        }
    }

    /// Takes over a buffer from its parts.
    ///
    /// # Safety
    ///
    /// `ptr` and `cap` are as [`RawBuf::into_raw_parts`] gave them for a `RawBuf<T, A>` whose
    /// allocator `alloc` is (or is equivalent to), or `cap` is 0 and `ptr` dangling and aligned.
    /// For a `T` sized 0 any `cap` is taken as `usize::MAX`.
    #[inline]
    pub unsafe fn from_raw_parts_in(ptr: NonNull<T>, cap: usize, alloc: A) -> RawBuf<T, A> {
        let cap = if is_zst::<T>() { usize::MAX } else { cap };
        RawBuf { ptr, cap, alloc, _owns: PhantomData }
    }

    /// Its pointer, capacity and allocator; nothing is freed.
    #[inline]
    pub fn into_raw_parts(self) -> (NonNull<T>, usize, A) {
        let me = ManuallyDrop::new(self);
        // SAFETY: `me` is never used or dropped again, so the allocator is moved out once.
        let alloc = unsafe { ptr::read(&me.alloc) };
        (me.ptr, me.cap, alloc)
    }

    /// The first slot; dangling when nothing is allocated.
    #[inline]
    pub const fn ptr(&self) -> *mut T {
        self.ptr.as_ptr()
    }

    #[inline]
    pub const fn non_null(&self) -> NonNull<T> {
        self.ptr
    }

    /// The slots it has; `usize::MAX` for a `T` sized 0.
    #[inline]
    pub const fn capacity(&self) -> usize {
        self.cap
    }

    #[inline]
    pub const fn allocator(&self) -> &A {
        &self.alloc
    }

    /// The layout of the block it holds, when it holds one.
    fn current(&self) -> Option<Layout> {
        if is_zst::<T>() || self.cap == 0 {
            return None;
        }
        // SAFETY: `cap` values of `T` were allocated (the invariant), so their array layout
        // was computed without overflow when the block was made.
        Some(unsafe { Layout::array::<T>(self.cap).unwrap_unchecked() })
    }

    /// Whether fitting `additional` more values after `len` requires growth.
    #[inline]
    pub fn needs_to_grow(&self, len: usize, additional: usize) -> bool {
        len > self.cap || additional > self.cap - len
    }

    /// Room for `additional` more values after `len`, doubling up to the layout limit,
    /// so pushes cost amortized constant time.
    #[inline]
    pub fn try_reserve(&mut self, len: usize, additional: usize) -> Result<(), AllocFailure> {
        if !self.needs_to_grow(len, additional) {
            return Ok(());
        }
        self.try_reserve_cold(len, additional, false)
    }

    #[cold]
    #[inline(never)]
    fn try_reserve_cold(
        &mut self,
        len: usize,
        additional: usize,
        exact: bool,
    ) -> Result<(), AllocFailure> {
        let overflow =
            AllocFailure::CapacityOverflow { what: type_name::<T>(), len, additional };
        let Some(required) = len.checked_add(additional) else { return Err(overflow) };
        let cap = if exact {
            required
        } else {
            growth_capacity::<T>(self.cap, required)
        };
        self.grow_to(cap, overflow)
    }

    /// [`RawBuf::try_reserve`], panicking with the [`AllocFailure`].
    #[inline]
    pub fn reserve(&mut self, len: usize, additional: usize) {
        if self.needs_to_grow(len, additional) {
            self.reserve_cold(len, additional);
        }
    }

    #[cold]
    #[inline(never)]
    fn reserve_cold(&mut self, len: usize, additional: usize) {
        if let Err(failure) = self.try_reserve_cold(len, additional, false) {
            fail_in(failure, &self.alloc);
        }
    }

    /// Room for exactly `additional` more values after `len` (the allocator may give more).
    #[inline]
    pub fn try_reserve_exact(&mut self, len: usize, additional: usize) -> Result<(), AllocFailure> {
        if !self.needs_to_grow(len, additional) {
            return Ok(());
        }
        self.try_reserve_cold(len, additional, true)
    }

    /// Moves the buffer to a block of `cap` values; `overflow` is the failure when that does
    /// not fit `isize::MAX` bytes. Only called when growing, so never for a `T` sized 0 (its
    /// capacity is `usize::MAX`, which no request exceeds).
    #[cold]
    #[inline(never)]
    fn grow_to(&mut self, cap: usize, overflow: AllocFailure) -> Result<(), AllocFailure> {
        debug_assert!(!is_zst::<T>() && cap > self.cap);
        let Ok(layout) = Layout::array::<T>(cap) else { return Err(overflow) };
        let refused = AllocFailure::Refused { what: type_name::<T>(), layout };
        let block = match self.current() {
            None => self.alloc.allocate(layout),
            // SAFETY: `ptr` is a block of `old` from this allocator (the invariant), and
            // `layout`'s size is larger with the same alignment.
            Some(old) => unsafe { self.alloc.grow(self.ptr.cast(), old, layout) },
        };
        let block = block.map_err(|_| refused)?;
        self.ptr = block.cast();
        self.cap = cap;
        Ok(())
    }

    /// Shrinks the buffer to `cap` values (no change when it is not smaller); 0 frees it.
    pub fn try_shrink_to(&mut self, cap: usize) -> Result<(), AllocFailure> {
        let Some(old) = self.current() else { return Ok(()) };
        if cap >= self.cap {
            return Ok(());
        }
        if cap == 0 {
            let old_ptr = self.ptr;
            self.ptr = NonNull::dangling();
            self.cap = 0;
            // SAFETY: the buffer owned this block for `old` and has detached it even if
            // the allocator unwinds after freeing it.
            unsafe { self.alloc.deallocate(old_ptr.cast(), old) };
            return Ok(());
        }
        // SAFETY: `cap < self.cap`, whose array layout fit.
        let layout = unsafe { Layout::array::<T>(cap).unwrap_unchecked() };
        // SAFETY: `ptr` is a block of `old` from this allocator, and `layout` is smaller with the
        // same alignment.
        let block = unsafe { self.alloc.shrink(self.ptr.cast(), old, layout) }
            .map_err(|_| AllocFailure::Refused { what: type_name::<T>(), layout })?;
        self.ptr = block.cast();
        self.cap = cap;
        Ok(())
    }

    /// [`RawBuf::try_shrink_to`], panicking with the [`AllocFailure`].
    pub fn shrink_to(&mut self, cap: usize) {
        if let Err(failure) = self.try_shrink_to(cap) {
            fail_in(failure, &self.alloc);
        }
    }
}

#[cfg(test)]
pub(crate) use tests::PanicDealloc;

#[cfg(test)]
mod tests {
    use core::alloc::{AllocError, Allocator, Layout};
    use core::cell::Cell;
    use core::panic::Location;
    use core::ptr::NonNull;
    use std::panic::{AssertUnwindSafe, catch_unwind};
    use std::string::String as StdString;

    use super::RawBuf;
    use crate::alloc_ref::{Describe, Full, Parent, Who};
    use crate::testing::{Counting, TestHeap};

    /// Free the next block before unwinding, then let cleanup run normally.
    pub(crate) struct PanicDealloc {
        heap: Counting<TestHeap>,
        armed: Cell<bool>,
    }

    impl PanicDealloc {
        pub(crate) fn new() -> Self {
            Self { heap: Counting::new(TestHeap), armed: Cell::new(false) }
        }

        pub(crate) fn arm(&self) {
            self.armed.set(true);
        }

        pub(crate) fn assert_empty(&self) {
            assert!(!self.armed.get(), "the injected deallocation never ran");
            self.heap.assert_empty();
        }
    }

    // SAFETY: all blocks come from the same tracked heap and are released there.
    unsafe impl Allocator for PanicDealloc {
        fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
            self.heap.allocate(layout)
        }

        /// # Safety
        /// Relinquish a live block from this allocator with a layout that fits it.
        unsafe fn deallocate(&self, ptr: NonNull<u8>, layout: Layout) {
            // SAFETY: the caller supplies a live block and its layout from this heap.
            unsafe { self.heap.deallocate(ptr, layout) };
            assert!(!self.armed.replace(false), "panic after deallocation");
        }
    }

    #[test]
    fn shrink_to_zero_detaches_before_deallocation() {
        let alloc = PanicDealloc::new();
        let mut buf = RawBuf::<u32, &PanicDealloc>::with_capacity_in(8, &alloc);
        alloc.arm();
        assert!(catch_unwind(AssertUnwindSafe(|| buf.try_shrink_to(0))).is_err());
        assert_eq!(buf.capacity(), 0);
        assert_eq!(buf.non_null(), NonNull::dangling());
        drop(buf);
        alloc.assert_empty();
    }

    /// An allocator that refuses every take and says why, as a full child of a parent would.
    struct FullChild;

    const PARENT: Parent = Parent { name: "test task frame", bound: 1 << 20 };

    // SAFETY: it hands out no block, so it frees none.
    unsafe impl Allocator for FullChild {
        fn allocate(&self, _: Layout) -> Result<NonNull<[u8]>, AllocError> {
            Err(AllocError)
        }
        /// # Safety
        /// No valid block can be passed here because allocation always fails.
        unsafe fn deallocate(&self, _: NonNull<u8>, _: Layout) {}
    }

    impl Describe for FullChild {
        fn refusal(&self) -> Option<Full> {
            let who = Who { name: "names arena", at: Location::caller(), parent: Some(PARENT) };
            Some(Full { who, bound: 4096, used: 4000, wanted: 1640 })
        }
    }

    impl Describe for &FullChild {
        fn refusal(&self) -> Option<Full> {
            FullChild.refusal()
        }
    }

    /// The same refusals, with no account: the control.
    struct Mute;

    // SAFETY: as `FullChild`'s.
    unsafe impl Allocator for Mute {
        fn allocate(&self, _: Layout) -> Result<NonNull<[u8]>, AllocError> {
            Err(AllocError)
        }
        /// # Safety
        /// No valid block can be passed here because allocation always fails.
        unsafe fn deallocate(&self, _: NonNull<u8>, _: Layout) {}
    }

    fn message_of(run: impl FnOnce()) -> StdString {
        let payload = match catch_unwind(AssertUnwindSafe(run)) {
            Ok(()) => panic!("the growth did not panic"),
            Err(payload) => payload,
        };
        match (payload.downcast_ref::<StdString>(), payload.downcast_ref::<&str>()) {
            (Some(text), _) => text.clone(),
            (None, Some(text)) => StdString::from(*text),
            (None, None) => panic!("a panic without text"),
        }
    }

    /// An infallible growth's panic names the allocator, its bound, its use, what it wanted and
    /// its parent. Replacing `fail_in` by `fail` in `RawBuf::reserve_cold` flips this.
    #[test]
    fn a_full_childs_panic_names_it_its_bound_and_its_parent() {
        let words = message_of(|| {
            let mut buf = RawBuf::<u8, &FullChild>::new_in(&FullChild);
            buf.reserve(0, 1640);
        });
        assert!(words.contains("1640 bytes aligned to 1 for `u8`"), "{words}");
        assert!(words.contains("`names arena`"), "{words}");
        assert!(words.contains("a share of `test task frame`'s 1048576 bytes"), "{words}");
        assert!(words.contains("4000 of its 4096 bytes used, 1640 more wanted"), "{words}");
        let words = message_of(|| drop(RawBuf::<u8, &FullChild>::with_capacity_in(8, &FullChild)));
        assert!(words.contains("`names arena`"), "with_capacity_in names it too: {words}");
    }

    /// The control: an allocator that keeps no account panics with the failure alone (the
    /// blanket `Describe` answers `None`), so the words above come from the allocator.
    #[test]
    fn an_allocator_without_an_account_panics_with_the_failure_alone() {
        let words = message_of(|| {
            let mut buf = RawBuf::<u8, &Mute>::new_in(&Mute);
            buf.reserve(0, 1640);
        });
        assert!(words.contains("for `u8`"), "{words}");
        assert!(!words.contains("is full"), "{words}");
    }
}

// SAFETY: `may_dangle` applies only to `T`. Drop frees the storage through the live
// allocator without reading or dropping any element. The container owns element drops.
unsafe impl<#[may_dangle] T, A: Allocator> Drop for RawBuf<T, A> {
    fn drop(&mut self) {
        if let Some(layout) = self.current() {
            // SAFETY: `ptr` is a block of `layout` from this allocator (the invariant), freed
            // once: this is the buffer's drop. No `T` is touched, which `may_dangle` needs.
            unsafe { self.alloc.deallocate(self.ptr.cast(), layout) };
        }
    }
}
