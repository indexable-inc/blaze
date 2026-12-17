//! Teardown for values that cross the driver's ordinary Rust return and callback boundaries.
//! Borrow only slices and str so no caller can detach storage from its allocator.

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, AllocFailure, DropWith};
use core::borrow::Borrow;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::ops::{Deref, DerefMut};

/// A capability vector that retains its teardown context across ordinary return boundaries.
/// The fixed teardown policy needs no per-vector function pointer.
pub struct Buffer<'a, T>(Vec<T>, Alloc<'a>);

const _: () = assert!(core::mem::size_of::<Buffer<'static, u8>>() <= 4 * core::mem::size_of::<usize>());

impl<T> Drop for Buffer<'_, T> {
    #[inline]
    fn drop(&mut self) {
        with alloc = self.1 { self.0.clear_and_free(); }
    }
}

impl<'a, T> Buffer<'a, T> {
    #[inline]
    pub(crate) fn from_cap(#[blaze::consumes] value: Vec<T>, alloc: Alloc<'a>) -> Self {
        Self(value, alloc)
    }

    #[inline]
    pub(crate) fn from_slice_in(items: &[T], alloc: Alloc<'a>) -> Self
    where
        T: Clone,
    {
        let value = with alloc = alloc { Vec::<T>::from_slice(items) };
        Self(value, alloc)
    }

    #[inline]
    pub(crate) fn from_elem_in(value: T, n: usize, alloc: Alloc<'a>) -> Self
    where
        T: Clone,
    {
        let items = with alloc = alloc { Vec::<T>::from_elem(value, n) };
        Self(items, alloc)
    }

    #[inline]
    pub(crate) fn reserve(&mut self, additional: usize) {
        with alloc = self.1 { self.0.reserve(additional) }
    }

    pub(crate) fn resize_with(&mut self, len: usize, mut make: impl FnMut() -> T) {
        self.truncate(len);
        self.reserve(len - self.len());
        while self.len() < len {
            self.push(make());
        }
    }

    pub(crate) fn retain(&mut self, mut keep: impl FnMut(&T) -> bool) {
        let mut write = 0;
        let mut read = 0;
        while let Some(item) = self.get(read) {
            if keep(item) {
                if write != read {
                    self.swap(write, read);
                }
                write += 1;
            }
            read += 1;
        }
        self.truncate(write);
    }

    #[inline]
    pub(crate) fn new_in(alloc: Alloc<'a>) -> Self {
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
    pub(crate) fn allocator(&self) -> &Alloc<'a> {
        &self.1
    }

    #[inline]
    pub fn as_slice(&self) -> &[T] {
        self.0.as_slice()
    }

    #[inline]
    pub fn as_mut_slice(&mut self) -> &mut [T] {
        self.0.as_mut_slice()
    }

    #[inline]
    pub(crate) fn pop(&mut self) -> Option<T> {
        self.0.pop()
    }

    #[inline]
    pub(crate) fn truncate(&mut self, len: usize) {
        self.0.truncate(len);
    }

    #[inline]
    pub(crate) fn clear(&mut self) {
        self.0.clear();
    }

    #[inline]
    pub fn push(&mut self, value: T) {
        with alloc = self.1 { self.0.push(value) }
    }

    #[inline]
    pub(crate) fn extend_from_slice(&mut self, values: &[T])
    where
        T: Clone,
    {
        with alloc = self.1 { self.0.extend_from_slice(values) }
    }

    #[inline]
    pub(crate) fn resize(&mut self, len: usize, value: T)
    where
        T: Clone,
    {
        with alloc = self.1 { self.0.resize(len, value) }
    }

    #[inline]
    pub(crate) fn dedup(&mut self)
    where
        T: Copy + PartialEq,
    {
        let mut previous = None;
        self.retain(|item| previous.replace(*item).as_ref() != Some(item));
    }
}

impl<T> Deref for Buffer<'_, T> {
    // Borrow only the elements. A mutable vector borrow could detach storage from its allocator.
    type Target = [T];

    #[inline]
    fn deref(&self) -> &Self::Target {
        self.as_slice()
    }
}

impl<T> DerefMut for Buffer<'_, T> {
    #[inline]
    fn deref_mut(&mut self) -> &mut Self::Target {
        self.as_mut_slice()
    }
}

impl<T: fmt::Debug> fmt::Debug for Buffer<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), f)
    }
}

impl<T: PartialEq> PartialEq for Buffer<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq> Eq for Buffer<'_, T> {}

impl<T> Extend<T> for Buffer<'_, T> {
    #[inline]
    fn extend<I: IntoIterator<Item = T>>(&mut self, items: I) {
        with alloc = self.1 { self.0.extend_from_iter(items) }
    }
}

impl<T> Borrow<[T]> for Buffer<'_, T> {
    fn borrow(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T: Hash> Hash for Buffer<'_, T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

/// Owns a diagnostic or command-line string, including during fallible formatting.
pub struct Text<'a>(String, Alloc<'a>);

impl Drop for Text<'_> {
    #[inline]
    fn drop(&mut self) {
        blaze_own::replace_linear(&mut self.0, String::new()).drop_with(self.1);
    }
}

impl<'a> Text<'a> {
    #[inline]
    pub(crate) fn new_in(alloc: Alloc<'a>) -> Self {
        Self(String::new(), alloc)
    }

    #[inline]
    pub(crate) fn from_str_in(s: &str, alloc: Alloc<'a>) -> Self {
        let text = with alloc = alloc { String::from_str(s) };
        Self(text, alloc)
    }

    #[inline]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    #[inline]
    pub(crate) fn push(&mut self, ch: char) {
        with alloc = self.1 { self.0.push(ch) }
    }

    #[inline]
    pub(crate) fn push_str(&mut self, s: &str) {
        with alloc = self.1 { self.0.push_str(s) }
    }
}

impl Deref for Text<'_> {
    type Target = str;

    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Write for Text<'_> {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.push_str(s);
        Ok(())
    }
}

impl fmt::Debug for Text<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl fmt::Display for Text<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self.as_str(), f)
    }
}

impl PartialEq for Text<'_> {
    fn eq(&self, other: &Self) -> bool {
        self.as_str() == other.as_str()
    }
}

impl Eq for Text<'_> {}
