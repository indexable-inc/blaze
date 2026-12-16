//! [`FrameDeque`]: a ring of values in an arena, that does not carry its allocator
//! (`UNMANAGED-RULES.md` section 2: "`VecDeque<T>`"). A method that may grow takes the arena
//! first (`q.push_back(&arena, x)`). Growth takes a fresh block of twice the room from the
//! arena and copies the ring into it in order, starting at slot 0; the old block is left to the
//! arena, never freed (`Arena`'s point 1). Dropping the ring drops its values and frees nothing.
//!
//! The room is a power of two, so a slot is `(head + i) & (cap - 1)`. 24 bytes: a pointer and
//! three `u32`s (head, length, room), so at most `2^31` values; `Option<FrameDeque>` is 24 too.

use core::{
    alloc::{Allocator, Layout},
    any::type_name,
    fmt,
    iter::FusedIterator,
    marker::PhantomData,
    mem::size_of,
    ops::{Index, IndexMut},
    ptr::{self, NonNull},
};

use crate::{
    brand::{Arena, Brand},
    error::{AllocFailure, fail_in},
    vec::Refused,
};
#[cfg(test)]
use crate::plant::{self, Plant};

/// The most values a ring holds, and a zero-sized value's room: a power of two that a `u32`
/// length reaches.
const MAX_CAP: u32 = 1 << 31;

/// The least room a ring takes when it first grows.
const MIN_CAP: u32 = 4;

/// A double-ended queue of `T` in the arena borrowed for `'a`: a ring that grows by doubling.
///
/// Invariants: `cap` is 0 or a power of two at most [`MAX_CAP`] (`MAX_CAP` for a zero-sized
/// `T`, whose `ptr` is dangling); `len <= cap`; `head < cap` (or 0 when `cap` is 0); slots
/// `(head + i) & (cap - 1)` for `i < len` hold initialized values, and when `cap > 0` for a
/// sized `T`, `ptr` is a block of the arena for `Layout::array::<T>(cap)`, live for `'a`.
pub struct FrameDeque<'a, T> {
    ptr: NonNull<T>,
    head: u32,
    len: u32,
    cap: u32,
    _brand: Brand<'a>,
    _owns: PhantomData<T>,
}

// SAFETY: the ring owns its values (`T: Send`) and holds no allocator; its drop drops values
// only.
unsafe impl<T: Send> Send for FrameDeque<'_, T> {}
// SAFETY: `&FrameDeque` reaches only `&T`.
unsafe impl<T: Sync> Sync for FrameDeque<'_, T> {}

impl<'a, T> FrameDeque<'a, T> {
    /// An empty ring: no allocation, no arena.
    #[inline]
    pub const fn new() -> FrameDeque<'a, T> {
        FrameDeque {
            ptr: NonNull::dangling(),
            head: 0,
            len: 0,
            cap: if size_of::<T>() == 0 { MAX_CAP } else { 0 },
            _brand: Brand::PHANTOM,
            _owns: PhantomData,
        }
    }

    /// An empty ring with room for at least `capacity` values.
    pub fn try_with_capacity_in(arena: &Arena<'a>, capacity: usize) -> Result<FrameDeque<'a, T>, AllocFailure> {
        let mut ring = FrameDeque::new();
        if capacity > ring.capacity() {
            ring.try_grow_to(arena, capacity)?;
        }
        Ok(ring)
    }

    /// [`FrameDeque::try_with_capacity_in`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn with_capacity_in(arena: &Arena<'a>, capacity: usize) -> FrameDeque<'a, T> {
        match FrameDeque::try_with_capacity_in(arena, capacity) {
            Ok(ring) => ring,
            Err(failure) => fail_in(failure, arena.inner()),
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len as usize
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The room, in values.
    #[inline]
    pub fn capacity(&self) -> usize {
        self.cap as usize
    }

    /// The slot of the `i`-th value from the front. For an unallocated ring, callers
    /// request only slot zero as the start of an empty slice.
    #[inline]
    fn slot(&self, i: u32) -> *mut T {
        let at = self.head.wrapping_add(i) & self.cap.wrapping_sub(1);
        // SAFETY: for positive capacity the mask gives `at < cap`. For zero capacity
        // both head and i are zero. In that case and for ZSTs the byte offset is zero
        // and the aligned dangling pointer is unchanged.
        unsafe { self.ptr.as_ptr().add(at as usize) }
    }

    /// Room for `wanted` values in a fresh block, the ring copied in order to its start.
    #[cold]
    #[inline(never)]
    fn try_grow_to(&mut self, arena: &Arena<'a>, wanted: usize) -> Result<(), AllocFailure> {
        let overflow =
            AllocFailure::CapacityOverflow { what: type_name::<T>(), len: self.len(), additional: wanted - self.len() };
        if wanted > MAX_CAP as usize {
            return Err(overflow);
        }
        let new_cap = (wanted as u32).max(MIN_CAP).next_power_of_two();
        let layout = Layout::array::<T>(new_cap as usize).map_err(|_| overflow)?;
        let refused = AllocFailure::Refused { what: type_name::<T>(), layout };
        // The newest block of the arena grows where it lies (`Arena`'s point 1); then only the
        // wrapped part of the ring moves, to just past the old room.
        if self.cap > 0 && size_of::<T>() > 0 {
            // SAFETY: `Layout::array::<T>(cap)` succeeded when the block was made (the
            // invariant), and `cap` has not changed since.
            let old = unsafe { Layout::array::<T>(self.cap as usize).unwrap_unchecked() };
            // SAFETY: `old` is this ring's block (the invariant), of more than zero bytes, from
            // an arena live for `'a`, owned by `&mut self`; `layout` is an array of the same
            // `T`, so the same alignment, of `new_cap > cap` slots.
            let grown = unsafe { arena.try_extend_top(self.ptr.cast(), old, layout) };
            if let Some(block) = grown.map_err(|_| refused)? {
                self.ptr = block.cast();
                self.grow_in_place(new_cap);
                return Ok(());
            }
        }
        let block = arena
            .inner()
            .allocate(layout)
            .map_err(|_| refused)?;
        let fresh: NonNull<T> = block.cast();
        let len = self.len as usize;
        if len > 0 {
            // The values from the head to the end of the block, then the wrapped rest.
            let first = (self.cap - self.head).min(self.len) as usize;
            let head = self.head as usize;
            // The plant copies the block as it lies, as if the ring never wrapped: only for a
            // full ring, whose every slot is live.
            #[cfg(test)]
            let (head, first) =
                if plant::on(Plant::FrameDequeGrowKeepsWrap) && self.len == self.cap { (0, len) } else { (head, first) };
            // SAFETY: slots `head..head + first` and `0..len - first` of the old block hold the
            // ring's values in order (the invariant; the plant reads `0..len` of a full ring,
            // all live, as only a full ring grows here); the fresh block has room for
            // `new_cap >= len` and overlaps nothing live.
            unsafe {
                ptr::copy_nonoverlapping(self.ptr.as_ptr().add(head), fresh.as_ptr(), first);
                ptr::copy_nonoverlapping(self.ptr.as_ptr(), fresh.as_ptr().add(first), len - first);
            }
        }
        self.ptr = fresh;
        self.head = 0;
        self.cap = new_cap;
        Ok(())
    }

    /// The ring's block, just grown in place from `cap` to `new_cap` slots, made a ring of
    /// `new_cap`: the values from the head to the old end stay; the wrapped rest, at slots
    /// `0..`, moves to just past the old end, where slot `(head + i) & (new_cap - 1)` now reads
    /// them.
    fn grow_in_place(&mut self, new_cap: u32) {
        let (cap, head, len) = (self.cap as usize, self.head as usize, self.len as usize);
        let wrapped = (head + len).saturating_sub(cap);
        // The plant as on the copying path: a full ring taken as it lies in the block, as if it
        // never wrapped (the head put at slot 0, nothing moved).
        #[cfg(test)]
        if plant::on(Plant::FrameDequeGrowKeepsWrap) && self.len == self.cap {
            self.head = 0;
            self.cap = new_cap;
            return;
        }
        if wrapped > 0 {
            // SAFETY: slots `0..wrapped` hold the ring's last values (it wraps: `head + len >
            // cap`); slots `cap..cap + wrapped` are the grown block's new bytes, in it since
            // `new_cap >= 2 * cap >= cap + wrapped` (powers of two, `wrapped <= len <= cap`),
            // and disjoint from `0..wrapped` (`wrapped <= cap`).
            unsafe { ptr::copy_nonoverlapping(self.ptr.as_ptr(), self.ptr.as_ptr().add(cap), wrapped) };
        }
        self.cap = new_cap;
    }

    /// Room for one more value.
    #[inline]
    fn try_room(&mut self, arena: &Arena<'a>) -> Result<(), AllocFailure> {
        if self.len < self.cap {
            return Ok(());
        }
        if size_of::<T>() == 0 {
            return Err(AllocFailure::CapacityOverflow { what: type_name::<T>(), len: self.len(), additional: 1 });
        }
        self.try_grow_to(arena, self.len() + 1)
    }

    /// Room for `additional` more values; a refusal leaves the ring as it was.
    pub fn try_reserve(&mut self, arena: &Arena<'a>, additional: usize) -> Result<(), AllocFailure> {
        let wanted = self.len().checked_add(additional).ok_or(AllocFailure::CapacityOverflow {
            what: type_name::<T>(),
            len: self.len(),
            additional,
        })?;
        if wanted <= self.capacity() {
            return Ok(());
        }
        self.try_grow_to(arena, wanted)
    }

    /// [`FrameDeque::try_reserve`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn reserve(&mut self, arena: &Arena<'a>, additional: usize) {
        if let Err(failure) = self.try_reserve(arena, additional) {
            fail_in(failure, arena.inner());
        }
    }

    /// `value` at the back; a refused growth gives it back with why, the ring as it was.
    pub fn try_push_back(&mut self, arena: &Arena<'a>, value: T) -> Result<(), Refused<T>> {
        if let Err(why) = self.try_room(arena) {
            return Err(Refused { value, why });
        }
        // SAFETY: `len < cap`: the slot after the back is free.
        unsafe { self.slot(self.len).write(value) };
        self.len += 1;
        Ok(())
    }

    /// [`FrameDeque::try_push_back`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn push_back(&mut self, arena: &Arena<'a>, value: T) {
        if let Err(refused) = self.try_push_back(arena, value) {
            fail_in(refused.why, arena.inner());
        }
    }

    /// Every item of `items` at the back, in order, room reserved first for the size hint's
    /// lower bound; a refused growth is returned, the ring holding what it held and every item
    /// pushed before. The item that did not fit and the rest of the iterator are dropped.
    pub fn try_extend(&mut self, arena: &Arena<'a>, items: impl IntoIterator<Item = T>) -> Result<(), AllocFailure> {
        let mut items = items.into_iter();
        self.try_reserve(arena, items.size_hint().0)?;
        while let Some(value) = items.next() {
            if self.len == self.cap {
                // Past the hint: room for this item and what the rest still promises. A
                // zero-sized `T` is full only at `MAX_CAP`, which `try_reserve` refuses.
                self.try_reserve(arena, items.size_hint().0.saturating_add(1))?;
            }
            // The plant writes an item that would go past the block's end before the head.
            #[cfg(test)]
            if plant::on(Plant::FrameDequeExtendWrapsToFront)
                && size_of::<T>() > 0
                && self.head as usize + self.len() >= self.capacity()
            {
                // `len < cap` (above), so `cap > 0` and the slot before the head is free.
                self.head = self.head.wrapping_sub(1) & (self.cap - 1);
                // SAFETY: that free slot, written once.
                unsafe { self.slot(0).write(value) };
                self.len += 1;
                continue;
            }
            // SAFETY: `len < cap` (the reserve above): the slot after the back is free.
            unsafe { self.slot(self.len).write(value) };
            self.len += 1;
        }
        Ok(())
    }

    /// [`FrameDeque::try_extend`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn extend(&mut self, arena: &Arena<'a>, items: impl IntoIterator<Item = T>) {
        if let Err(failure) = self.try_extend(arena, items) {
            fail_in(failure, arena.inner());
        }
    }

    /// `value` at the front; a refused growth gives it back with why, the ring as it was.
    pub fn try_push_front(&mut self, arena: &Arena<'a>, value: T) -> Result<(), Refused<T>> {
        if let Err(why) = self.try_room(arena) {
            return Err(Refused { value, why });
        }
        // `cap > 0` now: the slot before the head, wrapping.
        self.head = self.head.wrapping_sub(1) & (self.cap - 1);
        // SAFETY: `len < cap`: the slot before the old head is free.
        unsafe { self.slot(0).write(value) };
        self.len += 1;
        Ok(())
    }

    /// [`FrameDeque::try_push_front`], panicking with the refusal, naming the arena.
    #[track_caller]
    pub fn push_front(&mut self, arena: &Arena<'a>, value: T) {
        if let Err(refused) = self.try_push_front(arena, value) {
            fail_in(refused.why, arena.inner());
        }
    }

    /// Takes the front value off.
    pub fn pop_front(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        // SAFETY: `len > 0`: the head slot holds a value, read once (the head moves past it).
        let value = unsafe { self.slot(0).read() };
        self.head = self.head.wrapping_add(1) & (self.cap - 1);
        self.len -= 1;
        Some(value)
    }

    /// Takes the back value off.
    pub fn pop_back(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        // SAFETY: the old back slot holds a value, read once (no longer counted).
        Some(unsafe { self.slot(self.len).read() })
    }

    /// The `i`-th value from the front.
    #[inline]
    pub fn get(&self, i: usize) -> Option<&T> {
        if i >= self.len() {
            return None;
        }
        // SAFETY: `i < len`: a live slot, borrowed with `self`.
        Some(unsafe { &*self.slot(i as u32) })
    }

    /// The `i`-th value from the front, to change.
    #[inline]
    pub fn get_mut(&mut self, i: usize) -> Option<&mut T> {
        if i >= self.len() {
            return None;
        }
        // SAFETY: `i < len`: a live slot, borrowed alone with `&mut self`.
        Some(unsafe { &mut *self.slot(i as u32) })
    }

    #[inline]
    pub fn front(&self) -> Option<&T> {
        self.get(0)
    }

    #[inline]
    pub fn back(&self) -> Option<&T> {
        self.len().checked_sub(1).and_then(|i| self.get(i))
    }

    #[inline]
    pub fn front_mut(&mut self) -> Option<&mut T> {
        self.get_mut(0)
    }

    #[inline]
    pub fn back_mut(&mut self) -> Option<&mut T> {
        match self.len().checked_sub(1) {
            Some(i) => self.get_mut(i),
            None => None,
        }
    }

    #[inline]
    fn first_len(&self) -> u32 {
        if size_of::<T>() == 0 { self.len } else { (self.cap - self.head).min(self.len) }
    }

    /// The values in order, as the part from the head and the wrapped rest.
    pub fn as_slices(&self) -> (&[T], &[T]) {
        let first = self.first_len();
        // SAFETY: slots `head..head + first` and `0..len - first` hold the values in order (the
        // invariant), borrowed with `self`; a zero-sized `T`'s are all at the dangling pointer.
        unsafe {
            (
                core::slice::from_raw_parts(self.slot(0), first as usize),
                core::slice::from_raw_parts(self.ptr.as_ptr(), (self.len - first) as usize),
            )
        }
    }

    /// The values front to back.
    #[inline]
    pub fn iter(&self) -> Iter<'_, T> {
        let (first, rest) = self.as_slices();
        Iter { first: first.iter(), rest: rest.iter() }
    }

    /// Drops every value, keeping the room.
    pub fn clear(&mut self) {
        // Drop may mutate each slot, so keep the allocation's writable pointers.
        let first_len = self.first_len();
        let first = ptr::slice_from_raw_parts_mut(self.slot(0), first_len as usize);
        let rest = ptr::slice_from_raw_parts_mut(self.ptr.as_ptr(), (self.len - first_len) as usize);
        // Counted empty first: a drop that panics leaves no value counted twice.
        self.len = 0;
        self.head = 0;
        // The second half is dropped however the first's drops end.
        let _rest = core::mem::DropGuard::new(rest, |rest| {
            // SAFETY: the wrapped values, no longer counted, dropped once.
            unsafe { ptr::drop_in_place(rest) }
        });
        // SAFETY: the values from the head, no longer counted, dropped once.
        unsafe { ptr::drop_in_place(first) };
    }
}

impl<T> Default for FrameDeque<'_, T> {
    #[inline]
    fn default() -> Self {
        FrameDeque::new()
    }
}

// SAFETY: `#[may_dangle]` applies only to `T`. `clear` uses ring metadata to locate
// the values and only runs their drop glue. `_owns: PhantomData<T>` preserves the
// drop-check requirements of that glue, and `'a` keeps the storage live throughout.
unsafe impl<'a, #[may_dangle] T> Drop for FrameDeque<'a, T> {
    fn drop(&mut self) {
        if core::mem::needs_drop::<T>() {
            self.clear();
        }
    }
}

impl<T> Index<usize> for FrameDeque<'_, T> {
    type Output = T;

    #[track_caller]
    fn index(&self, i: usize) -> &T {
        match self.get(i) {
            Some(value) => value,
            None => panic!("FrameDeque index {i} out of range for length {}", self.len()),
        }
    }
}

impl<T> IndexMut<usize> for FrameDeque<'_, T> {
    #[track_caller]
    fn index_mut(&mut self, i: usize) -> &mut T {
        let len = self.len();
        match self.get_mut(i) {
            Some(value) => value,
            None => panic!("FrameDeque index {i} out of range for length {len}"),
        }
    }
}

impl<T: fmt::Debug> fmt::Debug for FrameDeque<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl<T: PartialEq> PartialEq for FrameDeque<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.iter().eq(other.iter())
    }
}

impl<T: Eq> Eq for FrameDeque<'_, T> {}

impl<'r, T> IntoIterator for &'r FrameDeque<'_, T> {
    type Item = &'r T;
    type IntoIter = Iter<'r, T>;

    #[inline]
    fn into_iter(self) -> Iter<'r, T> {
        self.iter()
    }
}

/// The values of a [`FrameDeque`] front to back ([`FrameDeque::iter`]).
pub struct Iter<'r, T> {
    first: core::slice::Iter<'r, T>,
    rest: core::slice::Iter<'r, T>,
}

// Not derived: a derive would ask `T: Clone`, and the iterator copies only two slice
// iterators (the `Debug` impl clones it for any `T: Debug`).
impl<T> Clone for Iter<'_, T> {
    #[inline]
    fn clone(&self) -> Self {
        Iter { first: self.first.clone(), rest: self.rest.clone() }
    }
}

impl<'r, T> Iterator for Iter<'r, T> {
    type Item = &'r T;

    #[inline]
    fn next(&mut self) -> Option<&'r T> {
        self.first.next().or_else(|| self.rest.next())
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let left = self.first.len() + self.rest.len();
        (left, Some(left))
    }
}

impl<T> DoubleEndedIterator for Iter<'_, T> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        self.rest.next_back().or_else(|| self.first.next_back())
    }
}

impl<T> ExactSizeIterator for Iter<'_, T> {}
impl<T> FusedIterator for Iter<'_, T> {}

impl<T: fmt::Debug> fmt::Debug for Iter<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.clone()).finish()
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = {
    assert!(size_of::<FrameDeque<'static, u64>>() == 24);
    assert!(size_of::<Option<FrameDeque<'static, u64>>>() == 24);
};

#[cfg(test)]
#[test]
fn wrapped_drop_mutates_slots_and_finishes_both_halves_on_unwind() {
    use core::cell::Cell;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    use crate::testing::{TestArena, TestArenaOpts};

    struct Item<'a> {
        digit: u32,
        order: &'a Cell<u32>,
        panic_at: u32,
    }
    impl Drop for Item<'_> {
        fn drop(&mut self) {
            let digit = core::mem::take(&mut self.digit);
            self.order.set(10 * self.order.get() + digit);
            assert_ne!(digit, self.panic_at, "injected drop panic");
        }
    }

    let storage = TestArena::new(TestArenaOpts { chunk: 1024 });
    let arena = storage.arena();
    for panic_at in [0, 1, 3] {
        for clear in [true, false] {
            let order = Cell::new(0);
            let item = |digit| Item { digit, order: &order, panic_at };
            let mut ring = FrameDeque::with_capacity_in(&arena, 4);
            ring.push_front(&arena, item(2));
            ring.push_front(&arena, item(1));
            ring.push_back(&arena, item(3));
            ring.push_back(&arena, item(4));
            assert_eq!(ring.as_slices().1.len(), 2);
            let result = if clear {
                let result = catch_unwind(AssertUnwindSafe(|| ring.clear()));
                assert!(ring.is_empty());
                drop(ring);
                result
            } else {
                catch_unwind(AssertUnwindSafe(|| drop(ring)))
            };
            assert_eq!(result.is_err(), panic_at != 0);
            assert_eq!(order.get(), 1234);
        }
    }
}
