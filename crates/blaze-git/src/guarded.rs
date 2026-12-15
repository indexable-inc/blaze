//! Shared lifetime-covariant, `#![forbid(unsafe_code)]` RAII guards and formatting helpers for
//! `blaze_own::cap::*` and `blaze_hash::cap::*` linear containers inside `blaze-git`.
use core::borrow::Borrow;
use core::fmt;
use core::hash::{Hash, Hasher};
use core::ops::{Deref, DerefMut};

use blaze_own::cap::{String, Vec};
use blaze_own::{Alloc, DropWith, LinearGuard};

// Accept any allocator borrow in the teardown callback so the guard stays covariant in `'a`,
// and hide the higher-ranked function pointer behind a nominal struct.
type Cleanup<'a, T> = LinearGuard<(T, Alloc<'a>), for<'b> fn((T, Alloc<'b>))>;

pub(crate) struct Guarded<'a, T> {
    inner: Cleanup<'a, T>,
}

impl<'a, T> Guarded<'a, T> {
    pub(crate) fn dismiss(#[blaze::consumes] self) -> (T, Alloc<'a>) {
        LinearGuard::dismiss(self.inner)
    }
}

impl<'a, T> Deref for Guarded<'a, T> {
    type Target = (T, Alloc<'a>);

    fn deref(&self) -> &Self::Target {
        &self.inner
    }
}

impl<'a, T> DerefMut for Guarded<'a, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.inner
    }
}

impl<T: fmt::Debug> fmt::Debug for Guarded<'_, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&self.inner.0, f)
    }
}

impl<T: PartialEq> PartialEq for Guarded<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.inner.0 == other.inner.0
    }
}

impl<T: Eq> Eq for Guarded<'_, T> {}

pub(crate) fn guard<'a, T: for<'b> DropWith<Alloc<'b>>>(
    #[blaze::consumes] value: T,
    alloc: Alloc<'a>,
) -> Guarded<'a, T> {
    fn release<T: for<'b> DropWith<Alloc<'b>>>(#[blaze::consumes] (value, alloc): (T, Alloc<'_>)) {
        value.drop_with(alloc);
    }
    Guarded { inner: LinearGuard::new((value, alloc), release::<T> as for<'b> fn((T, Alloc<'b>))) }
}

/// Owned UTF-8 in a Git result. The guard keeps the originating grant for teardown.
#[derive(PartialEq, Eq)]
pub struct Text<'a>(Guarded<'a, String>);

impl<'a> Text<'a> {
    pub(crate) fn new(text: &str) -> Self using alloc: Alloc<'a> {
        Self::from_guard(guard(String::from_str(text), alloc))
    }

    pub(crate) fn from_guard(#[blaze::consumes] value: Guarded<'a, String>) -> Self {
        Self(value)
    }

    /// Copy a string into the result's allocator.
    pub fn from_str_in(text: &str, alloc: Alloc<'a>) -> Self {
        with alloc = alloc { Self::new(text) }
    }

    /// Borrow the UTF-8 contents.
    pub fn as_str(&self) -> &str {
        self.0.0.as_str()
    }
}

impl Clone for Text<'_> {
    fn clone(&self) -> Self {
        Self::from_str_in(self.as_str(), self.0.1)
    }
}

impl Borrow<str> for Text<'_> {
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl Hash for Text<'_> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_str().hash(state);
    }
}

impl fmt::Debug for Text<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_str(), f)
    }
}

impl Deref for Text<'_> {
    type Target = str;

    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl fmt::Display for Text<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// A scratch vector whose guard releases the allocation on every exit path.
pub struct Scratch<'a, T>(Guarded<'a, Vec<T>>);

impl<'a, T> Scratch<'a, T> {
    /// Bind the allocator at a driver boundary.
    pub fn new_in(alloc: Alloc<'a>) -> Self {
        with alloc = alloc { Self::new() }
    }

    /// Reserve room for the given number of elements at a driver boundary.
    pub fn with_capacity_in(capacity: usize, alloc: Alloc<'a>) -> Self {
        with alloc = alloc { Self::with_capacity(capacity) }
    }

    /// Copy a slice into the result's allocator.
    pub fn from_slice_in(values: &[T], alloc: Alloc<'a>) -> Self
    where
        T: Clone,
    {
        with alloc = alloc { Self(guard(Vec::from_slice(values), alloc)) }
    }

    pub(crate) fn alloc(&self) -> Alloc<'a> {
        self.0.1
    }

    /// Grow with the grant already held for cleanup.
    pub fn push_in(&mut self, #[blaze::consumes] value: T) {
        with alloc = self.alloc() { self.0.0.push(value) }
    }

    pub(crate) fn new() -> Self using alloc: Alloc<'a> {
        Self(guard(Vec::new(), alloc))
    }

    pub(crate) fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'a> {
        Self(guard(Vec::with_capacity(capacity), alloc))
    }
}

impl<'s, T> IntoIterator for &'s Scratch<'_, T> {
    type Item = &'s T;
    type IntoIter = core::slice::Iter<'s, T>;

    fn into_iter(self) -> Self::IntoIter {
        self.as_slice().iter()
    }
}

impl<T> Deref for Scratch<'_, T> {
    type Target = Vec<T>;

    fn deref(&self) -> &Self::Target {
        &self.0.0
    }
}

impl<T> DerefMut for Scratch<'_, T> {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0.0
    }
}

impl<T: fmt::Debug> fmt::Debug for Scratch<'_, T> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_slice(), formatter)
    }
}

impl<T: PartialEq> PartialEq for Scratch<'_, T> {
    fn eq(&self, other: &Self) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl<T: Eq> Eq for Scratch<'_, T> {}

#[cfg(test)]
pub(crate) fn format_into(out: &mut String, args: fmt::Arguments<'_>) using alloc: Alloc<'_> {
    struct Writer<'s, 'a>(&'s mut String, Alloc<'a>);

    impl fmt::Write for Writer<'_, '_> {
        fn write_str(&mut self, text: &str) -> fmt::Result {
            with alloc = self.1 {
                self.0.push_str(text);
            }
            Ok(())
        }
    }

    blaze_own::text::format_into(&mut Writer(out, alloc), args);
}

#[cfg(test)]
pub(crate) fn format_scratch<'a>(
    alloc: Alloc<'a>,
    args: fmt::Arguments<'_>,
) -> Guarded<'a, String> {
    let mut buffer = guard(String::new(), alloc);
    with alloc = alloc {
        format_into(&mut buffer.0, args);
    }
    buffer
}

/// Keep the first of each equal run in an already sorted vector.
pub(crate) fn dedup_sorted<T: Copy + PartialEq>(values: &mut Vec<T>) {
    let mut kept = 0;
    for read in 0..values.len() {
        let value = values[read];
        if kept == 0 || values[kept - 1] != value {
            values[kept] = value;
            kept += 1;
        }
    }
    values.truncate(kept);
}
