//! Inline fixed-capacity vector (`FixedVec<T, N>`), after Zig's bounded array (rule 18: a table
//! a cap; rule 3: no fallback).
//!
//! Up to `N` values of `T` stored inline with zero heap allocation; a push past `N` is refused
//! with [`Full`], handing the value back and naming the capacity.

use core::{
    fmt,
    hash::{Hash, Hasher},
    iter::FusedIterator,
    mem::{ManuallyDrop, MaybeUninit},
    ops::{Deref, DerefMut, Range},
    ptr, slice,
};

/// A value [`FixedVec`] had no room for, handed back with its capacity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Full<T> {
    pub value: T,
    pub cap: usize,
}

impl<T> fmt::Display for Full<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "a fixed vector of `{}` is full at {} values",
            core::any::type_name::<T>(),
            self.cap
        )
    }
}

impl<T: fmt::Debug> core::error::Error for Full<T> {}

/// Shared-reference iterator over a [`FixedVec`].
pub type FixedIter<'a, T> = slice::Iter<'a, T>;

/// Owning iterator over a [`FixedVec`] (alias of [`IntoIter`]).
pub type FixedIntoIter<T, const N: usize> = IntoIter<T, N>;

/// Up to `N` values of `T`, stored inline with zero heap allocation.
///
/// Invariant: slots `0..self.len` hold initialized `T` values and slots `self.len..N` are
/// uninitialized.
pub struct FixedVec<T, const N: usize> {
    /// Slots `..len` hold values; the rest are empty.
    len: usize,
    slots: [MaybeUninit<T>; N],
}

impl<T, const N: usize> FixedVec<T, N> {
    /// Creates an empty fixed vector with compile-time capacity `N`.
    #[inline]
    pub const fn new() -> FixedVec<T, N> {
        FixedVec { len: 0, slots: [const { MaybeUninit::uninit() }; N] }
    }

    /// Number of stored values.
    #[inline]
    pub const fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` when no values are stored.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns `true` when all `N` inline slots are occupied.
    #[inline]
    pub const fn is_full(&self) -> bool {
        self.len == N
    }

    /// Compile-time inline capacity `N`.
    #[inline]
    pub const fn capacity(&self) -> usize {
        N
    }

    #[inline]
    fn base_ptr(&self) -> *const T {
        self.slots.as_ptr().cast()
    }

    #[inline]
    fn base_ptr_mut(&mut self) -> *mut T {
        self.slots.as_mut_ptr().cast()
    }

    /// Borrows the initialized prefix as a slice.
    #[inline]
    pub fn as_slice(&self) -> &[T] {
        // SAFETY: the first `len` slots hold initialized values.
        unsafe { slice::from_raw_parts(self.base_ptr(), self.len) }
    }

    /// Mutably borrows the initialized prefix as a slice.
    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        // SAFETY: the first `len` slots hold initialized values.
        unsafe { slice::from_raw_parts_mut(self.base_ptr_mut(), self.len) }
    }

    /// Appends `value` at the back, or hands it back in [`Full`] when all `N` slots are used.
    #[inline]
    pub fn push(&mut self, value: T) -> Result<(), Full<T>> {
        let Some(slot) = self.slots.get_mut(self.len) else {
            return Err(Full { value, cap: N });
        };
        slot.write(value);
        self.len += 1;
        Ok(())
    }

    /// Appends `value`, returning `Err(value)` when all `N` slots are occupied.
    #[inline]
    pub fn try_push(&mut self, value: T) -> Result<(), T> {
        self.push(value).map_err(|full| full.value)
    }

    /// Pushes each of `values` in order, stopping at the first with no room, which is handed back;
    /// the values before it stay pushed and the rest of `values` is not read.
    pub fn try_extend(&mut self, values: impl IntoIterator<Item = T>) -> Result<(), Full<T>> {
        for value in values {
            self.push(value)?;
        }
        Ok(())
    }

    /// Removes and returns the last value, or `None` when empty.
    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        let next_len = self.len.checked_sub(1)?;
        self.len = next_len;
        // SAFETY: slot `next_len` held a value the length no longer counts; it is read once.
        self.slots.get(next_len).map(|slot| unsafe { slot.assume_init_read() })
    }

    /// Inserts `value` at `index`, moving values from `index..len` one slot back; hands `value`
    /// back in [`Full`] when full.
    ///
    /// # Panics
    ///
    /// When `index > len`.
    #[track_caller]
    pub fn insert_shift(&mut self, index: usize, value: T) -> Result<(), Full<T>> {
        assert!(
            index <= self.len,
            "blaze_fixed::FixedVec::insert_shift: index {index} is out of bounds of the length {}",
            self.len
        );
        if self.len == N {
            return Err(Full { value, cap: N });
        }
        // SAFETY: `index <= len < N`: slots `index..len` move to `index + 1..len + 1`, inside the
        // array; slot `index` is then written.
        unsafe {
            let at = self.base_ptr_mut().add(index);
            ptr::copy(at, at.add(1), self.len - index);
            at.write(value);
        }
        self.len += 1;
        Ok(())
    }

    /// Removes and returns the value at `index`, shifting values after it one slot forward.
    ///
    /// # Panics
    ///
    /// When `index >= len`.
    #[track_caller]
    pub fn remove_shift(&mut self, index: usize) -> T {
        assert!(
            index < self.len,
            "blaze_fixed::FixedVec::remove_shift: index {index} is out of bounds of the length {}",
            self.len
        );
        self.len -= 1;
        // SAFETY: `index` held a value, read once; slots `index + 1..=len` move down over it.
        unsafe {
            let at = self.base_ptr_mut().add(index);
            let value = at.read();
            ptr::copy(at.add(1), at, self.len - index);
            value
        }
    }

    /// Removes and returns the value at `index`, moving the last value into its slot.
    ///
    /// # Panics
    ///
    /// When `index >= len`.
    #[track_caller]
    pub fn remove_swap(&mut self, index: usize) -> T {
        assert!(
            index < self.len,
            "blaze_fixed::FixedVec::remove_swap: index {index} is out of bounds of the length {}",
            self.len
        );
        let last = self.len - 1;
        self.as_mut_slice().swap(index, last);
        self.len = last;
        // SAFETY: `last` was `old_len - 1`, which held a value now excluded from `len`; read once.
        unsafe { self.base_ptr().add(last).read() }
    }

    /// Drops the values from `new_len` on; does nothing when `new_len >= len`. A drop that panics
    /// leaves the rest dropped too (the slice's drop goes on), and the length already cut.
    pub fn truncate(&mut self, new_len: usize) {
        if new_len >= self.len {
            return;
        }
        let tail = ptr::slice_from_raw_parts_mut(
            // SAFETY: `new_len < len <= N`.
            unsafe { self.base_ptr_mut().add(new_len) },
            self.len - new_len,
        );
        self.len = new_len;
        // SAFETY: the tail held values the length no longer counts, dropped once.
        unsafe { ptr::drop_in_place(tail) };
    }

    /// Drops all stored values and resets `len` to `0`.
    #[inline]
    pub fn clear(&mut self) {
        self.truncate(0);
    }

    /// Keeps the values `keep` says yes to, in order. A panic in `keep` or in a drop keeps the
    /// values not yet seen, after the ones kept.
    pub fn retain(&mut self, mut keep: impl FnMut(&mut T) -> bool) {
        /// Slots `..write` kept, `write..read` empty, `read..total` not yet seen. Every slot is
        /// reached from `base`, taken once: a second borrow of the slots would end the pointers
        /// taken from the first under the aliasing model.
        struct Compact<'a, T> {
            base: *mut T,
            len: &'a mut usize,
            read: usize,
            write: usize,
            total: usize,
        }
        impl<T> Drop for Compact<'_, T> {
            fn drop(&mut self) {
                let unseen = self.total - self.read;
                // SAFETY: the unseen slots move down to right after the kept ones; `copy`
                // allows the overlap.
                unsafe { ptr::copy(self.base.add(self.read), self.base.add(self.write), unseen) };
                *self.len = self.write + unseen;
            }
        }
        let total = self.len;
        // Nothing counts as held while the slots are in motion. The base and the length are
        // borrowed apart: two fields.
        self.len = 0;
        let base = self.slots.as_mut_ptr().cast::<T>();
        let mut at = Compact { base, len: &mut self.len, read: 0, write: 0, total };
        while at.read < at.total {
            // SAFETY: `read < total <= N` holds a value not yet seen.
            let slot = unsafe { at.base.add(at.read) };
            // SAFETY: as above; no other reference to it is live.
            if keep(unsafe { &mut *slot }) {
                if at.read != at.write {
                    // SAFETY: `write < read`: an empty slot; the value moves.
                    unsafe { ptr::copy_nonoverlapping(slot, at.base.add(at.write), 1) };
                }
                at.write += 1;
                at.read += 1;
            } else {
                // Seen before the drop, so a panicking drop does not drop it again.
                at.read += 1;
                // SAFETY: the value is dropped once; its slot is now in the empty run.
                unsafe { ptr::drop_in_place(slot) };
            }
        }
    }
}

/// The old names, whose cost the name did not say; each forwards to the one that says it.
impl<T, const N: usize> FixedVec<T, N> {
    #[deprecated(note = "linear: use `insert_shift`, which says so")]
    #[track_caller]
    #[inline]
    pub fn insert(&mut self, index: usize, value: T) -> Result<(), Full<T>> {
        self.insert_shift(index, value)
    }

    #[deprecated(note = "linear: use `remove_shift`, or `remove_swap` when order does not matter")]
    #[track_caller]
    #[inline]
    pub fn remove(&mut self, index: usize) -> T {
        self.remove_shift(index)
    }

    #[deprecated(note = "renamed `remove_swap`, beside `remove_shift`")]
    #[track_caller]
    #[inline]
    pub fn swap_remove(&mut self, index: usize) -> T {
        self.remove_swap(index)
    }
}

impl<T, const N: usize> Default for FixedVec<T, N> {
    #[inline]
    fn default() -> FixedVec<T, N> {
        FixedVec::new()
    }
}

impl<T, const N: usize> Drop for FixedVec<T, N> {
    fn drop(&mut self) {
        // SAFETY: the first `len` slots hold values, dropped once.
        unsafe { ptr::drop_in_place(self.as_mut_slice()) };
    }
}

impl<T, const N: usize> Deref for FixedVec<T, N> {
    type Target = [T];
    #[inline]
    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T, const N: usize> DerefMut for FixedVec<T, N> {
    #[inline]
    fn deref_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

impl<T: Clone, const N: usize> Clone for FixedVec<T, N> {
    fn clone(&self) -> FixedVec<T, N> {
        let mut out = FixedVec::new();
        for value in self.as_slice() {
            // The same length fits the same capacity `N`.
            if out.push(T::clone(value)).is_err() {
                break;
            }
        }
        out
    }
}

impl<T: fmt::Debug, const N: usize> fmt::Debug for FixedVec<T, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.as_slice()).finish()
    }
}

impl<T: PartialEq, const N: usize, const M: usize> PartialEq<FixedVec<T, M>> for FixedVec<T, N> {
    fn eq(&self, other: &FixedVec<T, M>) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq, const N: usize> Eq for FixedVec<T, N> {}

impl<T: Hash, const N: usize> Hash for FixedVec<T, N> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

impl<'a, T, const N: usize> IntoIterator for &'a FixedVec<T, N> {
    type Item = &'a T;
    type IntoIter = slice::Iter<'a, T>;
    #[inline]
    fn into_iter(self) -> slice::Iter<'a, T> {
        self.as_slice().iter()
    }
}

impl<'a, T, const N: usize> IntoIterator for &'a mut FixedVec<T, N> {
    type Item = &'a mut T;
    type IntoIter = slice::IterMut<'a, T>;
    #[inline]
    fn into_iter(self) -> slice::IterMut<'a, T> {
        self.as_mut_slice().iter_mut()
    }
}

impl<T, const N: usize> IntoIterator for FixedVec<T, N> {
    type Item = T;
    type IntoIter = IntoIter<T, N>;
    #[inline]
    fn into_iter(self) -> IntoIter<T, N> {
        let me = ManuallyDrop::new(self);
        // SAFETY: `me` is never dropped, so the slots move out once.
        let slots = unsafe { ptr::read(&me.slots) };
        IntoIter { slots, left: 0..me.len }
    }
}

/// A [`FixedVec`]'s values by value.
pub struct IntoIter<T, const N: usize> {
    slots: [MaybeUninit<T>; N],
    /// The slots still holding values.
    left: Range<usize>,
}

impl<T, const N: usize> Iterator for IntoIter<T, N> {
    type Item = T;
    #[inline]
    fn next(&mut self) -> Option<T> {
        let at = self.left.next()?;
        // SAFETY: slot `at` held a value no longer in `left`, read once.
        self.slots.get(at).map(|slot| unsafe { slot.assume_init_read() })
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.left.size_hint()
    }
}

impl<T, const N: usize> DoubleEndedIterator for IntoIter<T, N> {
    #[inline]
    fn next_back(&mut self) -> Option<T> {
        let at = self.left.next_back()?;
        // SAFETY: slot `at` held a value no longer in `left`, read once.
        self.slots.get(at).map(|slot| unsafe { slot.assume_init_read() })
    }
}

impl<T, const N: usize> ExactSizeIterator for IntoIter<T, N> {}

impl<T, const N: usize> FusedIterator for IntoIter<T, N> {}

impl<T, const N: usize> Drop for IntoIter<T, N> {
    fn drop(&mut self) {
        let left = ptr::slice_from_raw_parts_mut(
            // SAFETY: `left.start <= N`.
            unsafe { self.slots.as_mut_ptr().cast::<T>().add(self.left.start) },
            self.left.len(),
        );
        // SAFETY: the slots in `left` hold values, dropped once.
        unsafe { ptr::drop_in_place(left) };
    }
}
