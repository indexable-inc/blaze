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

/// A value [`FixedVec`] could not insert, handed back with its capacity.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Full<T> {
    pub value: T,
    pub cap: usize,
}

impl<T> fmt::Display for Full<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "cannot insert `{}` into a fixed vector of capacity {} because it is full or the index exceeds its length",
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
/// Invariant: `len <= N` and exactly the slots in `0..len` own live values.
/// This counts logical slots even when `T` is zero-sized.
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

    /// Borrows the initialized prefix as a slice.
    #[inline]
    #[expect(unsafe_code, reason = "only the initialized prefix can be viewed as T")]
    pub fn as_slice(&self) -> &[T] {
        let prefix = self.slots.get(..self.len).unwrap_or_default();
        // SAFETY: the first `len` slots hold initialized values.
        unsafe { slice::from_raw_parts(prefix.as_ptr().cast::<T>(), prefix.len()) }
    }

    /// Mutably borrows the initialized prefix as a slice.
    #[inline]
    #[expect(unsafe_code, reason = "only the initialized prefix can be viewed as T")]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        let prefix = self.slots.get_mut(..self.len).unwrap_or_default();
        // SAFETY: the first `len` slots hold initialized values.
        unsafe { slice::from_raw_parts_mut(prefix.as_mut_ptr().cast::<T>(), prefix.len()) }
    }

    /// Appends `value` at the back, or hands it back in [`Full`] when all `N` slots are used.
    #[inline]
    pub fn push(#[blaze::consumes] &mut self, #[blaze::consumes] value: T) -> Result<(), Full<T>> {
        let Some(slot) = self.slots.get_mut(self.len) else {
            return Err(Full { value, cap: N });
        };
        slot.write(value);
        self.len += 1;
        Ok(())
    }

    /// Appends `value`, returning `Err(value)` when all `N` slots are occupied.
    #[inline]
    pub fn try_push(#[blaze::consumes] &mut self, #[blaze::consumes] value: T) -> Result<(), T> {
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
    #[expect(unsafe_code, reason = "move out the slot excluded by shortening len")]
    pub fn pop(&mut self) -> Option<T> {
        let next_len = self.len.checked_sub(1)?;
        self.len = next_len;
        // SAFETY: slot `next_len` held a value the length no longer counts; it is read once.
        self.slots.get(next_len).map(|slot| unsafe { slot.assume_init_read() })
    }

    /// Inserts `value` at `index`, moving values from `index..len` one slot back; hands `value`
    /// back in [`Full`] when full or when `index > len`.
    #[track_caller]
    pub fn insert_shift(&mut self, index: usize, value: T) -> Result<(), Full<T>> {
        // Include the spare slot at len. A missing or empty range rejects
        // the insertion before modifying any initialized slot.
        let Some(tail) = self.slots.get_mut(index..=self.len) else {
            return Err(Full { value, cap: N });
        };
        let Some(last) = tail.last_mut() else {
            return Err(Full { value, cap: N });
        };
        last.write(value);
        tail.rotate_right(1);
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
        self.remove_at(index, "remove_shift", |tail| tail.rotate_left(1))
    }

    /// Removes and returns the value at `index`, moving the last value into its slot.
    ///
    /// # Panics
    ///
    /// When `index >= len`.
    #[track_caller]
    pub fn remove_swap(&mut self, index: usize) -> T {
        self.remove_at(index, "remove_swap", |tail| {
            if let Some((first, rest)) = tail.split_first_mut() {
                if let Some(last) = rest.last_mut() {
                    core::mem::swap(first, last);
                }
            }
        })
    }

    #[track_caller]
    fn remove_at(&mut self, index: usize, method: &str, move_to_end: impl FnOnce(&mut [T])) -> T {
        if let Some(tail) = self.as_mut_slice().get_mut(index..).filter(|tail| !tail.is_empty()) {
            move_to_end(tail);
            if let Some(value) = self.pop() {
                return value;
            }
        }
        panic!(
            "blaze_fixed::FixedVec::{method}: index {index} is out of bounds of the length {}",
            self.len
        )
    }

    /// Drops the values from `new_len` on; does nothing when `new_len >= len`. A drop that panics
    /// leaves the rest dropped too (the slice's drop goes on), and the length already cut.
    #[expect(unsafe_code, reason = "drop only the initialized tail after shortening len")]
    pub fn truncate(&mut self, new_len: usize) {
        if new_len >= self.len {
            return;
        }
        if let Some(tail) = self.slots.get_mut(new_len..self.len) {
            self.len = new_len;
            // SAFETY: the tail held values the length no longer counts, dropped once.
            unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(tail.as_mut_ptr().cast::<T>(), tail.len())) };
        }
    }

    /// Drops all stored values and resets `len` to `0`.
    #[inline]
    pub fn clear(&mut self) {
        self.truncate(0);
    }

    /// Keeps the values `keep` says yes to, in order. A panic in `keep` or in a drop keeps the
    /// values not yet seen, after the ones kept.
    #[expect(unsafe_code, reason = "the read cursor identifies the next live slot")]
    pub fn retain(&mut self, mut keep: impl FnMut(&mut T) -> bool) {
        /// Slots `..write` kept, `write..read` empty, `read..` not yet seen.
        struct Compact<'a, T> {
            slots: &'a mut [MaybeUninit<T>],
            len: &'a mut usize,
            read: usize,
            write: usize,
        }
        impl<T> Drop for Compact<'_, T> {
            fn drop(&mut self) {
                let unseen = self.slots.len() - self.read;
                if unseen != 0 && self.write < self.read {
                    // On unwind move all holes past the unseen suffix in one rotation.
                    if let Some(tail) = self.slots.get_mut(self.write..) {
                        tail.rotate_left(self.read - self.write);
                    }
                }
                *self.len = self.write + unseen;
            }
        }
        let Some(slots) = self.slots.get_mut(..self.len) else { return };
        // The guard owns the initialized slots until it restores the length.
        self.len = 0;
        let mut at = Compact { slots, len: &mut self.len, read: 0, write: 0 };
        while let Some(slot) = at.slots.get_mut(at.read) {
            // SAFETY: the unseen suffix starts with this live, exclusively borrowed slot.
            if keep(unsafe { slot.assume_init_mut() }) {
                // get_mut proved read < slots.len(), and write never passes read.
                if at.write < at.read {
                    at.slots.swap(at.read, at.write);
                }
                at.write += 1;
                at.read += 1;
            } else {
                // Seen before the drop, so a panicking drop does not drop it again.
                at.read += 1;
                // SAFETY: the value is dropped once; its slot is now in the empty run.
                unsafe { slot.assume_init_drop() };
            }
        }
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
        self.clear();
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
        for (slot, value) in out.slots.iter_mut().zip(self.as_slice()) {
            slot.write(T::clone(value));
            // Count each initialized slot immediately in case the next clone unwinds.
            out.len += 1;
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
    #[expect(unsafe_code, reason = "transfer the slot array out of a Drop type exactly once")]
    fn into_iter(self) -> IntoIter<T, N> {
        let me = ManuallyDrop::new(self);
        let left = 0..me.len;
        // SAFETY: `me` is never dropped, so the slots move out once.
        let slots = unsafe { ptr::read(&me.slots) };
        IntoIter { slots, left }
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
    #[expect(unsafe_code, reason = "move out the front slot removed from left")]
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
    #[expect(unsafe_code, reason = "move out the back slot removed from left")]
    fn next_back(&mut self) -> Option<T> {
        let at = self.left.next_back()?;
        // SAFETY: slot `at` held a value no longer in `left`, read once.
        self.slots.get(at).map(|slot| unsafe { slot.assume_init_read() })
    }
}

impl<T, const N: usize> ExactSizeIterator for IntoIter<T, N> {}

impl<T, const N: usize> FusedIterator for IntoIter<T, N> {}

impl<T, const N: usize> Drop for IntoIter<T, N> {
    #[expect(unsafe_code, reason = "only unyielded slots in left still own values")]
    fn drop(&mut self) {
        if let Some(left) = self.slots.get_mut(self.left.clone()) {
            // SAFETY: the slots in `left` hold values, dropped once.
            unsafe { ptr::drop_in_place(ptr::slice_from_raw_parts_mut(left.as_mut_ptr().cast::<T>(), left.len())) };
        }
    }
}
