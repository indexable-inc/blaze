//! Safe teardown for capability containers used as scratch storage.

use core::fmt;
use core::ops::{Deref, DerefMut};

use blaze_own::cap::Vec;
use blaze_own::{Alloc, DropWith, LinearGuard};

// Keep the guard covariant in the allocator borrow while hiding the higher-ranked fn pointer.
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

/// A scratch vector that releases its allocation on every exit path.
pub(crate) struct Scratch<'a, T>(Guarded<'a, Vec<T>>);

impl<'a, T> Scratch<'a, T> {
    pub(crate) fn new() -> Self using alloc: Alloc<'a> {
        Self(guard(Vec::new(), alloc))
    }

    pub(crate) fn with_capacity(capacity: usize) -> Self using alloc: Alloc<'a> {
        Self(guard(Vec::with_capacity(capacity), alloc))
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
