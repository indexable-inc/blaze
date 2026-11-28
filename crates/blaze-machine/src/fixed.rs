//! Zero-dependency, `#![forbid(unsafe_code)]`, inline fixed-capacity vector (`FixedVec<T, N>`).
//!
//! Backed by `[Option<T>; N]` so `blaze-machine` stays 100% `core`-only with zero `unsafe`,
//! zero global heap, and bounded inline capacity (rule 18 `bounded-progress`).

use core::fmt;
use core::iter::FusedIterator;

/// Value handed back when a [`FixedVec`] has reached its compile-time capacity `cap`.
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

/// Up to `N` values of `T` stored inline with zero `unsafe` and zero heap allocation.
///
/// Invariant: slots `0..self.len` hold `Some(value)` and slots `self.len..N` hold `None`.
pub struct FixedVec<T, const N: usize> {
    len: usize,
    slots: [Option<T>; N],
}

impl<T, const N: usize> FixedVec<T, N> {
    /// Creates an empty fixed vector with compile-time capacity `N`.
    #[inline]
    pub const fn new() -> Self {
        Self { len: 0, slots: [const { None }; N] }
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

    /// Appends `value`, or refuses cleanly with [`Full`] returning `value` when full.
    #[inline]
    pub fn push(&mut self, value: T) -> Result<(), Full<T>> {
        let Some(slot) = self.slots.get_mut(self.len) else {
            return Err(Full { value, cap: N });
        };
        *slot = Some(value);
        self.len += 1;
        Ok(())
    }

    /// Appends `value`, returning `Err(value)` when all `N` slots are occupied.
    #[inline]
    pub fn try_push(&mut self, value: T) -> Result<(), T> {
        self.push(value).map_err(|full| full.value)
    }

    /// Removes and returns the last value, or `None` when empty.
    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        let next_len = self.len.checked_sub(1)?;
        self.len = next_len;
        self.slots.get_mut(next_len).and_then(Option::take)
    }

    /// Borrows the value at `index`, or `None` if `index >= self.len()`.
    #[inline]
    pub fn get(&self, index: usize) -> Option<&T> {
        if index >= self.len {
            return None;
        }
        self.slots.get(index).and_then(Option::as_ref)
    }

    /// Mutably borrows the value at `index`, or `None` if `index >= self.len()`.
    #[inline]
    pub fn get_mut(&mut self, index: usize) -> Option<&mut T> {
        if index >= self.len {
            return None;
        }
        self.slots.get_mut(index).and_then(Option::as_mut)
    }

    /// Borrows the first stored value, or `None` if empty.
    #[inline]
    pub fn first(&self) -> Option<&T> {
        self.get(0)
    }

    /// Borrows the last stored value, or `None` if empty.
    #[inline]
    pub fn last(&self) -> Option<&T> {
        let idx = self.len.checked_sub(1)?;
        self.get(idx)
    }

    /// Drops all stored values and resets `len` to `0`.
    #[inline]
    pub fn clear(&mut self) {
        if let Some(used) = self.slots.get_mut(..self.len) {
            for slot in used {
                *slot = None;
            }
        }
        self.len = 0;
    }

    /// Iterates over stored values by shared reference in insertion order.
    #[inline]
    pub fn iter(&self) -> FixedIter<'_, T> {
        let slice = self.slots.get(..self.len).unwrap_or(&[]);
        FixedIter { slice }
    }
}

impl<T, const N: usize> Default for FixedVec<T, N> {
    #[inline]
    fn default() -> Self {
        Self::new()
    }
}

impl<T: fmt::Debug, const N: usize> fmt::Debug for FixedVec<T, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl<T: PartialEq, const N: usize> PartialEq for FixedVec<T, N> {
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.iter().eq(other.iter())
    }
}

impl<T: Eq, const N: usize> Eq for FixedVec<T, N> {}

/// Shared-reference iterator over a [`FixedVec`].
pub struct FixedIter<'a, T> {
    slice: &'a [Option<T>],
}

impl<'a, T> Iterator for FixedIter<'a, T> {
    type Item = &'a T;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        while let Some((first, rest)) = self.slice.split_first() {
            self.slice = rest;
            if let Some(val) = first.as_ref() {
                return Some(val);
            }
        }
        None
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let len = self.slice.len();
        (len, Some(len))
    }
}

impl<T> DoubleEndedIterator for FixedIter<'_, T> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        while let Some((last, rest)) = self.slice.split_last() {
            self.slice = rest;
            if let Some(val) = last.as_ref() {
                return Some(val);
            }
        }
        None
    }
}

impl<T> ExactSizeIterator for FixedIter<'_, T> {
    #[inline]
    fn len(&self) -> usize {
        self.slice.len()
    }
}

impl<T> FusedIterator for FixedIter<'_, T> {}

impl<'a, T, const N: usize> IntoIterator for &'a FixedVec<T, N> {
    type Item = &'a T;
    type IntoIter = FixedIter<'a, T>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Owning iterator over a [`FixedVec`].
pub struct FixedIntoIter<T, const N: usize> {
    slots: [Option<T>; N],
    front: usize,
    back: usize,
}

impl<T, const N: usize> Iterator for FixedIntoIter<T, N> {
    type Item = T;

    #[inline]
    fn next(&mut self) -> Option<Self::Item> {
        while self.front < self.back {
            let idx = self.front;
            self.front += 1;
            if let Some(val) = self.slots.get_mut(idx).and_then(Option::take) {
                return Some(val);
            }
        }
        None
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.back.saturating_sub(self.front);
        (rem, Some(rem))
    }
}

impl<T, const N: usize> DoubleEndedIterator for FixedIntoIter<T, N> {
    #[inline]
    fn next_back(&mut self) -> Option<Self::Item> {
        while self.front < self.back {
            self.back -= 1;
            if let Some(val) = self.slots.get_mut(self.back).and_then(Option::take) {
                return Some(val);
            }
        }
        None
    }
}

impl<T, const N: usize> ExactSizeIterator for FixedIntoIter<T, N> {
    #[inline]
    fn len(&self) -> usize {
        self.back.saturating_sub(self.front)
    }
}

impl<T, const N: usize> FusedIterator for FixedIntoIter<T, N> {}

impl<T, const N: usize> IntoIterator for FixedVec<T, N> {
    type Item = T;
    type IntoIter = FixedIntoIter<T, N>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        FixedIntoIter { slots: self.slots, front: 0, back: self.len }
    }
}
