//! Keeps canonical buffers paired with their teardown capability behind ordinary Rust APIs.

use blaze_own::cap::Vec;
use blaze_own::{Alloc, AllocFailure, DropWith, LinearGuard};
use core::fmt;
use core::ops::{Deref, DerefMut};

type WithAlloc<'a, T> = (T, Alloc<'a>);
pub(crate) type Guard<'a, T> = LinearGuard<WithAlloc<'a, T>, fn(WithAlloc<'a, T>)>;

pub(crate) fn guard<'a, T: DropWith<Alloc<'a>>>(#[blaze::consumes] value: T, alloc: Alloc<'a>) -> Guard<'a, T> {
    fn release<'a, T: DropWith<Alloc<'a>>>(#[blaze::consumes] (value, alloc): WithAlloc<'a, T>) {
        value.drop_with(alloc);
    }
    let release_fn: fn(WithAlloc<'a, T>) = release::<T>;
    LinearGuard::new((value, alloc), release_fn)
}

pub(crate) struct GuardedVec<'a, T>(Guard<'a, Vec<T>>);

impl<'a, T> GuardedVec<'a, T> {
    #[inline]
    pub(crate) fn new_in(alloc: Alloc<'a>) -> Self {
        Self(guard(Vec::new(), alloc))
    }

    #[inline]
    pub(crate) fn with_capacity_in(capacity: usize, alloc: Alloc<'a>) -> Self {
        let vec = with alloc = alloc { Vec::<T>::with_capacity(capacity) };
        Self(guard(vec, alloc))
    }

    #[inline]
    pub(crate) fn try_with_capacity_in(capacity: usize, alloc: Alloc<'a>) -> Result<Self, AllocFailure> {
        let vec = with alloc = alloc { Vec::<T>::try_with_capacity(capacity) }?;
        Ok(Self(guard(vec, alloc)))
    }

    #[inline]
    pub(crate) fn allocator(&self) -> Alloc<'a> {
        self.0.1
    }

    #[inline]
    pub(crate) fn push(&mut self, value: T) {
        let alloc = self.0.1;
        with alloc = alloc { self.0.0.push(value) }
    }

    #[inline]
    pub(crate) fn try_push(&mut self, value: T) -> Result<(), blaze_own::Refused<T>> {
        let alloc = self.0.1;
        with alloc = alloc { self.0.0.try_push(value) }
    }

    #[inline]
    pub(crate) fn extend_from_slice(&mut self, values: &[T])
    where
        T: Clone,
    {
        let alloc = self.0.1;
        with alloc = alloc { self.0.0.extend_from_slice(values) }
    }

    #[inline]
    pub(crate) fn resize(&mut self, len: usize, value: T)
    where
        T: Clone,
    {
        let alloc = self.0.1;
        with alloc = alloc { self.0.0.resize(len, value) }
    }

    #[inline]
    pub(crate) fn dedup(&mut self)
    where
        T: Copy + PartialEq,
    {
        self.dedup_by(|a, b| *a == *b);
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
    type Target = Vec<T>;

    #[inline]
    fn deref(&self) -> &Self::Target {
        &self.0.0
    }
}

impl<T> DerefMut for GuardedVec<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0.0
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
