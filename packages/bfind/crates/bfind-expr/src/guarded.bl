//! Keep the teardown grant with the guard when a query crosses a thread or function boundary.

use core::fmt;
use core::ops::{Deref, DerefMut};

use blaze_own::cap::Vec;
use blaze_own::{AllocFailure, DropWith, Refused, SharedAlloc, replace_linear};

/// The payload is a zero-allocator vector. Expose only slices so callers cannot exchange
/// allocations between guards or grow a vector with a different grant.
pub struct GuardedVec<'a, T> {
    values: Vec<T>,
    grant: SharedAlloc<'a>,
}

impl<T> Drop for GuardedVec<'_, T> {
    #[blaze::consumes]
    fn drop(&mut self) {
        replace_linear(&mut self.values, Vec::new()).drop_with(self.grant.local());
    }
}

impl<'a, T> GuardedVec<'a, T> {
    pub fn new_in(alloc: SharedAlloc<'a>) -> Self {
        Self { values: Vec::new(), grant: alloc }
    }

    pub fn try_with_capacity_in(len: usize, alloc: SharedAlloc<'a>) -> Result<Self, AllocFailure> {
        let mut out = Self::new_in(alloc);
        with alloc = alloc.local() {
            out.values.try_reserve_exact(len)?;
        }
        Ok(out)
    }

    pub fn try_from_slice_in(slice: &[T], alloc: SharedAlloc<'a>) -> Result<Self, AllocFailure>
    where
        T: Clone,
    {
        let mut out = Self::try_with_capacity_in(slice.len(), alloc)?;
        out.try_extend_from_slice(slice)?;
        Ok(out)
    }

    pub fn try_reserve(&mut self, additional: usize) -> Result<(), AllocFailure> {
        with alloc = self.grant.local() {
            self.values.try_reserve(additional)
        }
    }

    pub fn try_push(&mut self, value: T) -> Result<(), Refused<T>> {
        with alloc = self.grant.local() {
            self.values.try_push(value)
        }
    }

    pub fn try_extend_from_slice(&mut self, slice: &[T]) -> Result<(), AllocFailure>
    where
        T: Clone,
    {
        with alloc = self.grant.local() {
            self.values.try_extend_from_slice(slice)
        }
    }

    pub fn pop(&mut self) -> Option<T> {
        self.values.pop()
    }

    pub fn truncate(&mut self, len: usize) {
        self.values.truncate(len);
    }

    pub fn as_slice(&self) -> &[T] {
        self.values.as_slice()
    }

    pub fn as_mut_slice(&mut self) -> &mut [T] {
        self.values.as_mut_slice()
    }

    pub fn dedup_by(&mut self, mut same: impl FnMut(&mut T, &mut T) -> bool) {
        let mut kept = 1;
        for read in 1..self.len() {
            let Some((prefix, rest)) = self.split_at_mut_checked(read) else { return };
            let Some((next, previous)) = rest.first_mut().zip(prefix.get_mut(kept - 1)) else {
                return;
            };
            if !same(next, previous) {
                if kept != read {
                    self.swap(kept, read);
                }
                kept += 1;
            }
        }
        self.truncate(kept);
    }
}

impl<T> Deref for GuardedVec<'_, T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T> DerefMut for GuardedVec<'_, T> {
    fn deref_mut(&mut self) -> &mut [T] {
        self.as_mut_slice()
    }
}

impl<T: fmt::Debug> fmt::Debug for GuardedVec<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.as_slice().fmt(f)
    }
}

impl<T: PartialEq> PartialEq for GuardedVec<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

/// Reversal lets each move take the last initialized slot. Early exit drops all unvisited items.
pub struct IntoIter<'a, T>(GuardedVec<'a, T>);

impl<'a, T> IntoIterator for GuardedVec<'a, T> {
    type Item = T;
    type IntoIter = IntoIter<'a, T>;

    fn into_iter(mut self) -> Self::IntoIter {
        self.reverse();
        IntoIter(self)
    }
}

impl<T> Iterator for IntoIter<'_, T> {
    type Item = T;

    fn next(&mut self) -> Option<T> {
        self.0.pop()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.0.len();
        (remaining, Some(remaining))
    }
}
