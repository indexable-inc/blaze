//! [`InlineVec<T, N, A>`] holds up to `N` values inline before spilling to the heap.
//! Zero-sized values never spill.
//!
//! # Layout and floor
//!
//! When `T` has nonzero size, the `capacity` field doubles as a tag. Up to `N`, it counts
//! inline values. Above `N`, it gives the heap block's capacity and the second word of
//! the heap pair holds the count. So
//! `size_of::<InlineVec<T, N, A>>()` is `8 + max(N * size_of::<T>(), 16) + size_of::<A>()`
//! (rounded to `T`'s alignment), the least a spilling vector with an allocator can be. Per
//! value: `size_of::<T>()`. A push, a read or a pop touches the header's line and the value's,
//! one line when they share it (inline, `N * size_of::<T>()` up to 56 bytes); spilled, a read
//! is one extra dependent load (the heap pointer), as `Vec`'s.
//!
//! It never moves back inline on its own: once spilled it stays spilled until
//! [`InlineVec::try_shrink_to_fit`] is called, so a vector that shrinks and grows again does not
//! copy back and forth.
//!
//! For zero-sized types, `capacity` always stores the count, even above `N`, and
//! [`InlineVec::capacity`] returns `usize::MAX`. [`InlineVec::as_ptr`] returns the
//! union's aligned address even when `N == 0`.
//!
//! # Measured (`examples/inline_vec.rs`, release, one Mac run, 2026-11-15)
//!
//! Before: `InlineVec<u32, 4>` against `Vec<u32>`, ns per vector made, filled, summed and
//! dropped: 3 values 12.3 against 10.0, 8 values 31.6 against 36.4, 64 values 309 against 169.
//! Cause read from the code (not profiled): each push branched on the state three times
//! (`len`, `capacity`, `parts_mut`) with the growth path inlined into the loop, so the spilled
//! loop was not `Vec`'s; `drop` was an out-of-line call even inline with nothing to drop.
//! Fix: `try_push` reads the state once and keeps growth cold and out of line,
//! `try_extend_from_slice` reads it once per slice, `drop` returns at once inline for a `T`
//! with no drop. After (2026-11-15, one run, this machine): 3 values 2.51 against `Vec`'s
//! 10.88, 8 values 15.92 against 32.82, 64 values 105.76 against 145.42: ahead at every size.

use core::alloc::{Allocator, Layout};
use core::{
    any::type_name,
    fmt,
    hash::{Hash, Hasher},
    mem::{DropGuard, ManuallyDrop, MaybeUninit, size_of},
    ops::{Deref, DerefMut, Range},
    ptr::{self, NonNull},
    slice,
};

use blaze_own::{AllocFailure, Refused};

use crate::{
    error::{fail, overflow, refused},
    plant::{self, Plant},
};

/// The storage: `N` inline slots, or a heap block's pointer and the count of values in it.
///
/// # Invariant (the owner's)
///
/// Inline, the first `capacity` slots hold values. For a ZST this count alone
/// records ownership. Otherwise it cannot exceed `N`. Only a non-ZST can spill,
/// with `capacity > N`. Then `heap.0` is a block `alloc` gave
/// for `Layout::array::<T>(capacity)`, its first `heap.1` slots hold values, `heap.1 <=
/// capacity`.
// Both fields start at offset zero, including a zero-length inline array.
#[repr(C)]
union Data<T, const N: usize> {
    inline: ManuallyDrop<[MaybeUninit<T>; N]>,
    heap: (NonNull<T>, usize),
}

/// Holds up to `N` values inline before spilling to a block of `A`. Zero-sized values never spill.
pub struct InlineVec<T, const N: usize, A: Allocator> {
    /// The count, inline; the heap block's capacity, spilled (see [`Data`]).
    capacity: usize,
    data: Data<T, N>,
    alloc: A,
}

// SAFETY: the vector owns its values and its block uniquely, as a `Vec` does: sending it sends
// the values (`T: Send`) and the allocator that frees the block (`A: Send`).
unsafe impl<T: Send, const N: usize, A: Allocator + Send> Send for InlineVec<T, N, A> {}
// SAFETY: a shared `&InlineVec` gives out only `&T` (`T: Sync`) and `&A` (`A: Sync`).
unsafe impl<T: Sync, const N: usize, A: Allocator + Sync> Sync for InlineVec<T, N, A> {}

/// Frees a heap block when dropped, so a value's panicking drop still frees it.
struct FreeBlock<'a, A: Allocator> {
    alloc: &'a A,
    block: NonNull<u8>,
    layout: Layout,
}

impl<A: Allocator> Drop for FreeBlock<'_, A> {
    fn drop(&mut self) {
        // SAFETY: made only in `InlineVec::drop`, for the vector's live block and the layout it
        // was allocated with; the vector is being dropped, so nothing frees it again.
        unsafe { self.alloc.deallocate(self.block, self.layout) }
    }
}

#[cold]
#[inline(never)]
#[track_caller]
fn out_of_bounds(what: &'static str, index: usize, len: usize) -> ! {
    panic!("blaze_kit: index {index} is out of bounds of a `{what}` of {len} values")
}

impl<T, const N: usize, A: Allocator> InlineVec<T, N, A> {
    const INLINE_CAPACITY: usize = if size_of::<T>() == 0 { usize::MAX } else { N };

    /// An empty inline vector. Zero-sized values never allocate, even beyond `N`.
    #[inline]
    pub const fn new_in(alloc: A) -> InlineVec<T, N, A> {
        InlineVec {
            capacity: 0,
            data: Data { inline: ManuallyDrop::new([const { MaybeUninit::uninit() }; N]) },
            alloc,
        }
    }

    /// An empty vector with room for `capacity` values. Allocates only if `capacity > N`
    /// and `T` has nonzero size.
    pub fn try_with_capacity_in(capacity: usize, alloc: A) -> Result<InlineVec<T, N, A>, AllocFailure> {
        let mut vec = InlineVec::new_in(alloc);
        if capacity > Self::INLINE_CAPACITY {
            vec.try_grow_to(capacity)?;
        }
        Ok(vec)
    }

    /// [`InlineVec::try_with_capacity_in`], panicking with the refusal.
    pub fn with_capacity_in(capacity: usize, alloc: A) -> InlineVec<T, N, A> {
        match Self::try_with_capacity_in(capacity, alloc) {
            Ok(vec) => vec,
            Err(failure) => fail(failure),
        }
    }

    /// A vector of clones of `values`.
    pub fn try_from_slice_in(values: &[T], alloc: A) -> Result<InlineVec<T, N, A>, AllocFailure>
    where
        T: Clone,
    {
        let mut vec = InlineVec::try_with_capacity_in(values.len(), alloc)?;
        vec.try_extend_from_slice(values)?;
        Ok(vec)
    }

    /// Whether the values are in a heap block.
    #[inline(always)]
    pub const fn spilled(&self) -> bool {
        self.capacity > Self::INLINE_CAPACITY
    }

    #[inline]
    pub fn len(&self) -> usize {
        if self.spilled() {
            // SAFETY: spilled, so `heap` is the field in use (`Data`'s invariant).
            unsafe { self.data.heap.1 }
        } else {
            self.capacity
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The values it holds without growing, unlimited up to `usize::MAX` for ZSTs.
    #[inline]
    pub fn capacity(&self) -> usize {
        if self.spilled() { self.capacity } else { Self::INLINE_CAPACITY }
    }

    pub fn allocator(&self) -> &A {
        &self.alloc
    }

    /// The first slot.
    #[inline]
    pub fn as_ptr(&self) -> *const T {
        if self.spilled() {
            // SAFETY: spilled, so `heap` is the field in use.
            unsafe { self.data.heap.0.as_ptr() }
        } else {
            ptr::from_ref(&self.data).cast::<T>()
        }
    }

    /// The first slot, writable.
    #[inline]
    pub fn as_mut_ptr(&mut self) -> *mut T {
        self.parts_mut().0
    }

    /// The first slot and the count of values, writable.
    #[inline]
    fn parts_mut(&mut self) -> (*mut T, &mut usize) {
        if self.spilled() {
            // SAFETY: spilled, so `heap` is the field in use.
            let heap = unsafe { &mut self.data.heap };
            (heap.0.as_ptr(), &mut heap.1)
        } else {
            (ptr::from_mut(&mut self.data).cast::<T>(), &mut self.capacity)
        }
    }

    #[inline]
    pub fn as_slice(&self) -> &[T] {
        // SAFETY: Data's initialized prefix is in one live allocation borrowed
        // for self's lifetime. The array or heap layout bounds the byte length.
        // Even when empty or zero-sized the union's address is non-null and
        // aligned for T, and all ZST pointer offsets have zero byte displacement.
        unsafe { slice::from_raw_parts(self.as_ptr(), self.len()) }
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        let (first, len) = self.parts_mut();
        let len = *len;
        // SAFETY: as `as_slice`, and `&mut self` makes the borrow unique.
        unsafe { slice::from_raw_parts_mut(first, len) }
    }

    /// Resize a live spill, preserving the old block on refusal.
    fn try_resize_block(&mut self, new_cap: usize) -> Result<(), AllocFailure> {
        if !self.spilled() || new_cap <= N || new_cap < self.len() {
            return Err(overflow(type_name::<Self>(), self.len(), 0));
        }
        // SAFETY: spilled, so the heap pair describes our unique live block.
        let (block, len) = unsafe { self.data.heap };
        let what = type_name::<Self>();
        let old = Layout::array::<T>(self.capacity).map_err(|_| overflow(what, len, 0))?;
        let new = Layout::array::<T>(new_cap).map_err(|_| overflow(what, len, new_cap - len))?;
        // Allocator forbids unwinding. Defensively detach in case a broken
        // allocator unwinds after releasing the block. This can leak values
        // or storage on that contract violation. Any bytes are valid for
        // [MaybeUninit<T>; N], and an empty vector never reads the old pair.
        let old_cap = core::mem::replace(&mut self.capacity, 0);
        // SAFETY: old matches the live allocation, both layouts are nonzero
        // with T's alignment, and the smaller still holds every live value.
        // The capacity comparison chooses the required size ordering.
        let resized = unsafe {
            if new_cap > old_cap {
                self.alloc.grow(block.cast(), old, new)
            } else {
                self.alloc.shrink(block.cast(), old, new)
            }
        };
        match resized {
            Ok(grant) => {
                self.data.heap = (grant.cast::<T>(), len);
                self.capacity = new_cap;
                Ok(())
            }
            Err(_) => {
                self.capacity = old_cap;
                Err(refused(what, new))
            }
        }
    }

    /// Moves the values to a block of exactly `new_cap` slots, which is above `N` and at least
    /// the length; refused with nothing changed.
    fn try_grow_to(&mut self, new_cap: usize) -> Result<(), AllocFailure> {
        if self.spilled() {
            return self.try_resize_block(new_cap);
        }
        let len = self.capacity;
        let what = type_name::<Self>();
        if new_cap <= Self::INLINE_CAPACITY {
            return Ok(());
        }
        let new_layout = Layout::array::<T>(new_cap).map_err(|_| overflow(what, len, new_cap - len))?;
        let kept = if plant::on(Plant::SpillDropsLast) && len > 0 { len - 1 } else { len };
        let block = self.alloc.allocate(new_layout).map_err(|_| refused(what, new_layout))?;
        let to = block.cast::<T>();
        // SAFETY: the first `len <= N` inline slots hold values. The fresh,
        // disjoint block holds more than N slots. Overwriting the union
        // immediately after the copy transfers ownership without dropping T.
        unsafe { ptr::copy_nonoverlapping(self.data.inline.as_ptr().cast::<T>(), to.as_ptr(), len) };
        self.data.heap = (to, kept);
        self.capacity = new_cap;
        Ok(())
    }

    /// Room for `additional` more values, growing by doubling.
    fn try_grow_for(&mut self, additional: usize) -> Result<(), AllocFailure> {
        let (len, cap) = (self.len(), self.capacity());
        let Some(needed) = len.checked_add(additional) else {
            return Err(overflow(type_name::<Self>(), len, additional));
        };
        if needed <= cap {
            return Ok(());
        }
        self.try_grow_to(needed.max(cap.saturating_mul(2)).max(4))
    }

    /// Room for `additional` more values; refused with nothing changed.
    #[inline]
    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> {
        self.try_grow_for(additional)
    }

    /// [`InlineVec::try_reserve`], panicking with the refusal.
    pub fn reserve(&mut self, additional: usize) {
        if let Err(failure) = self.try_reserve(additional) {
            fail(failure);
        }
    }

    /// Room for exactly `additional` more values (or `N + 1` slots, the least a spilled block
    /// has); refused with nothing changed.
    pub fn try_reserve_exact(&mut self, additional: usize) -> Result<(), AllocFailure> {
        let (len, cap) = (self.len(), self.capacity());
        let Some(needed) = len.checked_add(additional) else {
            return Err(overflow(type_name::<Self>(), len, additional));
        };
        if needed <= cap {
            return Ok(());
        }
        self.try_grow_to(needed)
    }

    /// Gives back the room past the values: back inline when they fit `N`, else a block of
    /// exactly their count. The one way a spilled vector goes back inline.
    pub fn try_shrink_to_fit(&mut self) -> Result<(), AllocFailure> {
        if !self.spilled() {
            return Ok(());
        }
        let len = self.len();
        if len <= N {
            // SAFETY: spilled, so heap holds our live allocation.
            let block = unsafe { self.data.heap.0 };
            let old_layout = Layout::array::<T>(self.capacity)
                .map_err(|_| overflow(type_name::<Self>(), len, 0))?;
            self.data.inline = ManuallyDrop::new([const { MaybeUninit::uninit() }; N]);
            // SAFETY: the block's first `len` slots hold values; `inline` (now the field in
            // use) has `N >= len` slots and lives in `self`, not in the block. The values move.
            unsafe { ptr::copy_nonoverlapping(block.as_ptr(), (*self.data.inline).as_mut_ptr().cast::<T>(), len) };
            self.capacity = len;
            // SAFETY: `block` was `alloc`'s, made with `old_layout`, and holds no value now.
            unsafe { self.alloc.deallocate(block.cast(), old_layout) };
        } else if len < self.capacity {
            return self.try_resize_block(len);
        }
        Ok(())
    }

    /// Appends `value`, or gives it back with the refusal and nothing changed.
    ///
    /// The state is read once: inline with room, one compare and a store; spilled with room,
    /// `Vec::push`'s code (a compare of length and capacity, a store). Growth, the spill
    /// included, is out of line and cold, so the loop a push sits in carries no growth code.
    #[inline]
    pub fn try_push(&mut self, value: T) -> Result<(), Refused<T>> {
        if self.capacity < Self::INLINE_CAPACITY {
            let first = ptr::from_mut(&mut self.data).cast::<T>();
            // SAFETY: free inline slot, or a zero-byte write at the aligned
            // union address for a ZST. The count has room for one more.
            unsafe { first.add(self.capacity).write(value) };
            self.capacity += 1;
            return Ok(());
        }
        if self.spilled() {
            // SAFETY: spilled, so `heap` is the field in use.
            let heap = unsafe { &mut self.data.heap };
            if heap.1 < self.capacity {
                // SAFETY: slot `heap.1` is inside the block (below its capacity) and free.
                unsafe { heap.0.as_ptr().add(heap.1).write(value) };
                heap.1 += 1;
                return Ok(());
            }
        }
        self.push_grown(value)
    }

    /// A push that grows first: the spill, or a full block.
    #[cold]
    #[inline(never)]
    fn push_grown(&mut self, value: T) -> Result<(), Refused<T>> {
        if let Err(why) = self.try_grow_for(1) {
            return Err(Refused { value, why });
        }
        let (first, len) = self.parts_mut();
        // SAFETY: there is room now, so slot `len` is inside the storage and holds no value.
        unsafe { first.add(*len).write(value) };
        *len += 1;
        Ok(())
    }

    /// [`InlineVec::try_push`], panicking with the refusal.
    #[inline]
    pub fn push(&mut self, value: T) {
        if let Err(refused) = self.try_push(value) {
            fail(refused.why);
        }
    }

    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        let (first, len) = self.parts_mut();
        if *len == 0 {
            return None;
        }
        *len -= 1;
        // SAFETY: slot `len` held a value, which is now outside the count and read once.
        Some(unsafe { first.add(*len).read() })
    }

    /// Inserts `value` at `index`, shifting the rest right; refused with the value back and
    /// nothing changed. An index beyond the initialized prefix is refused.
    #[track_caller]
    pub fn try_insert(&mut self, index: usize, value: T) -> Result<(), Refused<T>> {
        let len = self.len();
        if index > len {
            return Err(Refused { value, why: overflow(type_name::<Self>(), index, 1) });
        }
        if let Err(why) = self.try_grow_for(1) {
            return Err(Refused { value, why });
        }
        let (first, count) = self.parts_mut();
        // SAFETY: `index <= len < capacity`: the values from `index` move one slot right into
        // room the storage has, then slot `index` takes the new one.
        unsafe {
            let at = first.add(index);
            ptr::copy(at, at.add(1), len - index);
            at.write(value);
        }
        *count = len + 1;
        Ok(())
    }

    /// Panics if `index` exceeds the length or the vector cannot grow.
    #[track_caller]
    pub fn insert(&mut self, index: usize, value: T) {
        if index > self.len() {
            out_of_bounds(type_name::<Self>(), index, self.len());
        }
        if let Err(refused) = self.try_insert(index, value) {
            fail(refused.why);
        }
    }

    /// Takes out the value at `index`, shifting the rest left. An index past the end panics.
    #[track_caller]
    pub fn remove(&mut self, index: usize) -> T {
        let len = self.len();
        if index >= len {
            out_of_bounds(type_name::<Self>(), index, len);
        }
        let (first, count) = self.parts_mut();
        // SAFETY: `index < len`: the value is read once, and the values after it move left over
        // its slot, within the count.
        let value = unsafe {
            let at = first.add(index);
            let value = at.read();
            ptr::copy(at.add(1), at, len - index - 1);
            value
        };
        *count = len - 1;
        value
    }

    /// Takes out the value at `index`, the last value moving into its place. An index past the
    /// end panics.
    #[track_caller]
    pub fn swap_remove(&mut self, index: usize) -> T {
        let len = self.len();
        if index >= len {
            out_of_bounds(type_name::<Self>(), index, len);
        }
        let (first, count) = self.parts_mut();
        // SAFETY: `index < len`: the value is read once, then the last value (perhaps the same
        // slot, which `copy` allows) moves into its slot and leaves the count.
        let value = unsafe {
            let at = first.add(index);
            let value = at.read();
            ptr::copy(first.add(len - 1), at, 1);
            value
        };
        *count = len - 1;
        value
    }

    /// Keeps the first `len` values, dropping the rest through slice drop glue.
    pub fn truncate(&mut self, len: usize) {
        let (first, count) = self.parts_mut();
        let old = *count;
        if len >= old {
            return;
        }
        *count = len;
        // SAFETY: slots `len..old` held values and are now outside the count: dropped once.
        unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(first.add(len), old - len)) };
    }

    pub fn clear(&mut self) {
        self.truncate(0);
    }

    /// Drops the values in `range` and shifts the rest left. Invalid ranges panic.
    /// The tail is restored even if a drop panics.
    #[track_caller]
    pub fn remove_range(&mut self, range: Range<usize>) {
        let len = self.len();
        assert!(range.start <= range.end, "blaze_kit: reversed removal range");
        if range.end > len {
            out_of_bounds(type_name::<Self>(), range.end, len);
        }
        let (first, count) = self.parts_mut();
        *count = range.start;
        let _restore = DropGuard::new((), |()| {
            // SAFETY: the live tail moves into the gap after slice drop, including on unwind.
            unsafe { ptr::copy(first.add(range.end), first.add(range.start), len - range.end) };
            *count = len - (range.end - range.start);
        });
        // SAFETY: slots in the range are initialized and excluded from the count.
        unsafe {
            ptr::drop_in_place(ptr::slice_from_raw_parts_mut(first.add(range.start), range.end - range.start));
        }
    }

    /// Keeps the values `keep` says to, in order. Unvisited values survive a panic.
    pub fn retain(&mut self, mut keep: impl FnMut(&mut T) -> bool) {
        let (first, count) = self.parts_mut();
        let len = *count;
        *count = 0;
        let mut progress = DropGuard::new((0usize, 0usize), |(read, kept)| {
            if kept < read && read < len {
                // SAFETY: the initialized tail moves left over the gap, possibly
                // overlapping. It includes the current element on predicate
                // panic and excludes it on drop panic.
                unsafe { ptr::copy(first.add(read), first.add(kept), len - read) };
            }
            *count = kept + (len - read);
        });
        for at in 0..len {
            let kept = progress.1;
            // SAFETY: slot `at` holds a value not yet visited (`kept <= at`); a kept one moves to
            // slot `kept`, which holds none (moved or dropped before), a removed one is dropped
            // once. Record each removal before calling user drop code.
            unsafe {
                let slot = first.add(at);
                if keep(&mut *slot) {
                    if kept != at {
                        ptr::copy_nonoverlapping(slot, first.add(kept), 1);
                    }
                    *progress = (at + 1, kept + 1);
                } else {
                    *progress = (at + 1, kept);
                    ptr::drop_in_place(slot);
                }
            }
        }
    }

    /// Appends clones of `values`; refused with nothing changed. A panicking clone keeps those
    /// appended before it.
    pub fn try_extend_from_slice(&mut self, values: &[T]) -> Result<(), AllocFailure>
    where
        T: Clone,
    {
        self.try_grow_for(values.len())?;
        // The state is read once for the whole slice.
        let (first, count) = self.parts_mut();
        for value in values {
            // SAFETY: room for all of `values` was made, so slot `count` is free.
            unsafe { first.add(*count).write(value.clone()) };
            *count += 1;
        }
        Ok(())
    }

    /// A copy in a clone of the allocator; refused with nothing made.
    pub fn try_clone(&self) -> Result<InlineVec<T, N, A>, AllocFailure>
    where
        T: Clone,
        A: Clone,
    {
        InlineVec::try_from_slice_in(self.as_slice(), self.alloc.clone())
    }
}

impl<T, const N: usize, A: Allocator> Drop for InlineVec<T, N, A> {
    #[inline]
    fn drop(&mut self) {
        if !self.spilled() {
            if core::mem::needs_drop::<T>() {
                self.clear();
            }
            return;
        }
        // SAFETY: spilled, so heap owns a live, non-null allocation.
        let (block, len) = unsafe { self.data.heap };
        let layout = match Layout::array::<T>(self.capacity) {
            Ok(layout) => layout,
            Err(_) => fail(overflow(type_name::<Self>(), 0, self.capacity)),
        };
        let _free = FreeBlock { alloc: &self.alloc, block: block.cast(), layout };
        self.capacity = 0;
        // SAFETY: we detached the heap's initialized prefix. Slice drop
        // consumes it exactly once before the guard frees the block, even
        // on unwind. The guard borrows only the disjoint allocator field.
        unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(block.as_ptr(), len)) };
    }
}

impl<T: Clone, const N: usize, A: Allocator + Clone> Clone for InlineVec<T, N, A> {
    fn clone(&self) -> Self {
        match self.try_clone() {
            Ok(copy) => copy,
            Err(failure) => fail(failure),
        }
    }
}

impl<T, const N: usize, A: Allocator> Extend<T> for InlineVec<T, N, A> {
    fn extend<It: IntoIterator<Item = T>>(&mut self, values: It) {
        let values = values.into_iter();
        if let Err(failure) = self.try_reserve(values.size_hint().0) {
            fail(failure);
        }
        for value in values {
            self.push(value);
        }
    }
}

impl<T, const N: usize, A: Allocator> Deref for InlineVec<T, N, A> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T, const N: usize, A: Allocator> DerefMut for InlineVec<T, N, A> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

impl<T, const N: usize, A: Allocator> AsRef<[T]> for InlineVec<T, N, A> {
    fn as_ref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<'a, T, const N: usize, A: Allocator> IntoIterator for &'a InlineVec<T, N, A> {
    type Item = &'a T;
    type IntoIter = slice::Iter<'a, T>;

    fn into_iter(self) -> slice::Iter<'a, T> {
        self.as_slice().iter()
    }
}

impl<'a, T, const N: usize, A: Allocator> IntoIterator for &'a mut InlineVec<T, N, A> {
    type Item = &'a mut T;
    type IntoIter = slice::IterMut<'a, T>;

    fn into_iter(self) -> slice::IterMut<'a, T> {
        self.as_mut_slice().iter_mut()
    }
}

impl<T: fmt::Debug, const N: usize, A: Allocator> fmt::Debug for InlineVec<T, N, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.as_slice()).finish()
    }
}

impl<T: PartialEq, const N: usize, const M: usize, A: Allocator, B: Allocator> PartialEq<InlineVec<T, M, B>>
    for InlineVec<T, N, A>
{
    fn eq(&self, other: &InlineVec<T, M, B>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: PartialEq, const N: usize, A: Allocator> PartialEq<[T]> for InlineVec<T, N, A> {
    fn eq(&self, other: &[T]) -> bool {
        self.as_slice() == other
    }
}

impl<T: Eq, const N: usize, A: Allocator> Eq for InlineVec<T, N, A> {}

impl<T: Hash, const N: usize, A: Allocator> Hash for InlineVec<T, N, A> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}
