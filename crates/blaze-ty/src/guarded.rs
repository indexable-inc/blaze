//! Keeps canonical buffers paired with their teardown capability behind ordinary Rust APIs.

use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith};
use core::fmt;
use core::ops::{Deref, DerefMut};

// Only Drop can empty the slot, so every borrow sees the initialized pair.
pub(crate) struct Guard<'a, T: DropWith<Alloc<'a>>> {
    pair: Option<(T, Alloc<'a>)>,
}

pub(crate) fn guard<'a, T: DropWith<Alloc<'a>>>(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> Guard<'a, T> {
    Guard { pair: Some((value, alloc)) }
}

impl<'a, T: DropWith<Alloc<'a>>> Drop for Guard<'a, T> {
    fn drop(&mut self) {
        if let Some((value, alloc)) = blaze_own::take_option(&mut self.pair) {
            value.drop_with(alloc);
        }
    }
}

impl<'a, T: DropWith<Alloc<'a>>> Deref for Guard<'a, T> {
    type Target = (T, Alloc<'a>);

    fn deref(&self) -> &Self::Target {
        let Some(pair) = &self.pair else { unreachable!() };
        pair
    }
}

impl<'a, T: DropWith<Alloc<'a>>> DerefMut for Guard<'a, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        let Some(pair) = &mut self.pair else { unreachable!() };
        pair
    }
}

/// A capability vector that retains its teardown context across ordinary return boundaries.
/// The fixed teardown policy needs no per-vector function pointer.
pub struct GuardedVec<'a, T>(Vec<T>, Alloc<'a>);

const _: () = assert!(core::mem::size_of::<GuardedVec<'static, u8>>() <= 4 * core::mem::size_of::<usize>());

impl<T> Drop for GuardedVec<'_, T> {
    #[inline]
    fn drop(&mut self) {
        with alloc = self.1 { self.0.clear_and_free(); }
    }
}

impl<'a, T> GuardedVec<'a, T> {
    /// Arm one local per field before teardown starts. Locals drop in reverse
    /// declaration order, including when another field's deallocation unwinds.
    #[inline]
    pub(crate) fn take_from(field: &mut Vec<T>, alloc: Alloc<'a>) -> Self {
        Self(blaze_own::replace_linear(field, Vec::new()), alloc)
    }

    #[inline]
    pub(crate) const fn new_in(alloc: Alloc<'a>) -> Self {
        Self(Vec::new(), alloc)
    }

    #[inline]
    pub fn with_capacity_in(capacity: usize, alloc: Alloc<'a>) -> Self {
        let vec = with alloc = alloc { Vec::<T>::with_capacity(capacity) };
        Self(vec, alloc)
    }

    #[inline]
    pub(crate) fn try_with_capacity_in(capacity: usize, alloc: Alloc<'a>) -> Result<Self, AllocFailure> {
        let vec = with alloc = alloc { Vec::<T>::try_with_capacity(capacity) }?;
        Ok(Self(vec, alloc))
    }

    #[inline]
    pub fn as_slice(&self) -> &[T] {
        self.0.as_slice()
    }

    #[inline]
    pub(crate) fn as_mut_slice(&mut self) -> &mut [T] {
        self.0.as_mut_slice()
    }

    #[inline]
    pub fn pop(&mut self) -> Option<T> {
        self.0.pop()
    }

    #[inline]
    pub(crate) fn truncate(&mut self, len: usize) {
        self.0.truncate(len);
    }

    #[inline]
    pub fn push(&mut self, value: T) {
        with alloc = self.1 { self.0.push(value) }
    }

    #[inline]
    pub(crate) fn try_push(&mut self, value: T) -> Result<(), blaze_own::Refused<T>> {
        with alloc = self.1 { self.0.try_push(value) }
    }

    #[inline]
    pub fn resize(&mut self, len: usize, value: T)
    where
        T: Clone,
    {
        with alloc = self.1 { self.0.resize(len, value) }
    }

    #[inline]
    pub(crate) fn dedup_by(&mut self, mut same: impl FnMut(&mut T, &mut T) -> bool) {
        let len = self.len();
        if len <= 1 {
            return;
        }
        let mut write = 1;
        for read in 1..len {
            let (head, tail) = self.as_mut_slice().split_at_mut(read);
            if !same(&mut tail[0], &mut head[write - 1]) {
                if write != read {
                    self.as_mut_slice().swap(write, read);
                }
                write += 1;
            }
        }
        self.truncate(write);
    }
}

impl<T> Deref for GuardedVec<'_, T> {
    // Borrow only the elements. A mutable vector borrow could detach storage from its allocator.
    type Target = [T];

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl<T> DerefMut for GuardedVec<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.as_mut_slice()
    }
}

impl<T: fmt::Debug> fmt::Debug for GuardedVec<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), f)
    }
}

impl<T: PartialEq> PartialEq for GuardedVec<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq> Eq for GuardedVec<'_, T> {}
